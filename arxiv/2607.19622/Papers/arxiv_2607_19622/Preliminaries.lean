module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Negative-index
   $u$-deformed homogeneous functions and Ramanujan partial theta functions", arXiv:2607.19622v1,
   https://arxiv.org/abs/2607.19622. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QBinomial
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Preliminaries on $q$-Series, Deformed Basic Hypergeometric Series, and Partial Theta Functions

Algebraic and analytic preliminaries for `arXiv:2607.19622v1` (Ronald Orozco López, *Negative-index
$u$-deformed homogeneous functions and Ramanujan partial theta functions*), formalizing Section 2
and the base API for Ramanujan's two-variable partial theta function from Section 6.

Classical Section 2 identities inherited directly from `PaperLib.Analysis.QCalculus.QBinomial`:
* Eq. (2): `TauCeti.qPochhammerInf_eq_qPochhammer_mul` and
  `QCalculus.complexQPochhammer_natCast`.
* Eq. (3), Eq. (4): `TauCeti.qPochhammer_add`,
  `QCalculus.qPochhammer_mul_inv_pow_eq`.
* Gaussian quotient and ${}_1\phi_0$ $q$-binomial theorem:
  `QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one`, `QCalculus.basicHypergeom_one_zero`,
  `QCalculus.hasSum_qBinomial`, `QCalculus.tsum_qBinomial`.

## Main declarations

* `multiQPochhammer`, `multiQPochhammerInf`, `qPochhammer_eq_sum_qBinom`, `choose_two_add`,
  `intBinomTwo`, `intBinomTwo_natCast`, `intBinomTwo_add`, `intBinomTwo_sub`, `choose_two_sub_nat`.
* `genQBinom`, `genQBinom_natCast`, `genQBinom_eq_zero_iff`, `genQBinom_ne_zero_of_forall`,
  `genQBinom_add_one_succ`, `genQBinom_add_one_succ'`, `mul_genQBinom_sub_cpow`,
  `one_sub_pow_mul_genQBinom_succ`, `genQBinom_eq_qPochhammer_div`, `genQBinom_neg`,
  `genQBinom_neg_one`.
* `deformedBasicHypergeomTerm`, `deformedBasicHypergeom`,
  `summable_norm_deformedBasicHypergeomTerm_of_lt`, `differentiable_deformedBasicHypergeom_of_lt`,
  `summable_norm_deformedBasicHypergeomTerm_of_eq`, `differentiableOn_deformedBasicHypergeom_of_eq`,
  `not_summable_deformedBasicHypergeomTerm_of_gt`, `deformedBasicHypergeom_pow_eq`,
  `halfIntUpperParams`, `halfIntLowerParams`, `deformedBasicHypergeom_half_int_eq`.
* `jacksonDiff`, `formalJacksonDiff`, `jacksonDiff_of_ne_zero`, `jacksonDiff_iter_comp_mul_left`,
  `coeff_formalJacksonDiff_iter`, `jacksonDiff_iter_mul`, `jacksonDiff_iter_mul_brace`,
  `jacksonDiff_cpow`, `jacksonDiff_iter_cpow`, `jacksonDiff_iter_zpow_neg_eq_genQBinom`,
  `jacksonDiff_iter_zpow_neg`, `jacksonDiff_iter_eq_sum`.
* `formalPartialTheta`, `partialThetaTerm`, `partialTheta`, `summable_norm_partialThetaTerm`,
  `differentiable_partialTheta_left`, `norm_partialTheta_le`, `partialTheta_one_right`,
  `formalPartialTheta_eq_one_add_X_mul_rescale`, `partialTheta_eq_one_add_mul`.

## Source correspondence

* Section 2.1 (`main.tex` lines 102–136): `multiQPochhammer`, `multiQPochhammerInf`,
  `qPochhammer_eq_sum_qBinom`, `genQBinom_add_one_succ` and
  `genQBinom_add_one_succ'`, `genQBinom_eq_qPochhammer_div`, `genQBinom_neg` and
  `genQBinom_neg_one`, `choose_two_add`, `intBinomTwo_sub` and `choose_two_sub_nat`.
* Section 2.2 (`main.tex` lines 137–211): `deformedBasicHypergeomTerm`,
  `deformedBasicHypergeom`, convergence/divergence theorems (lines 168–172),
  `deformedBasicHypergeom_pow_eq` and `deformedBasicHypergeom_half_int_eq` (lines 175–210).
* Section 2.3 (`main.tex` lines 214–233): `jacksonDiff`, `formalJacksonDiff`,
  `jacksonDiff_iter_mul_brace` and `jacksonDiff_iter_mul`,
  `jacksonDiff_iter_zpow_neg_eq_genQBinom` and `jacksonDiff_iter_zpow_neg`,
  `jacksonDiff_iter_eq_sum`.
* Section 6.1 (`main.tex` line 855): `formalPartialTheta`, `partialThetaTerm`, `partialTheta`,
  `partialTheta_one_right`, `partialTheta_eq_one_add_mul`.

## Formalization Notes

None in Section 2 or the base partial theta definition (routine nonvanishing conditions
$a_i q^k \ne 1$ and $b_j q^k \ne 1$ for basic hypergeometric series are made explicit).
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2607_19622

/-! ### Multi-parameter $q$-shifted factorials and quadratic binomial identities -/

section ShiftedFactorialsAndBinomTwo

section CommRing

variable {R : Type*} [CommRing R]

/-- Finite multi-parameter $q$-shifted factorial $(a_1, \dots, a_m; q)_n = \prod_i (a_i; q)_n$. -/
def multiQPochhammer {m : ℕ} (a : Fin m → R) (q : R) (n : ℕ) : R :=
  ∏ i, TauCeti.qPochhammer (a i) q n

/-- Defining product formula for `multiQPochhammer`. -/
theorem multiQPochhammer_def {m : ℕ} (a : Fin m → R) (q : R) (n : ℕ) :
    multiQPochhammer a q n = ∏ i, TauCeti.qPochhammer (a i) q n := by rfl

/-- At order `n = 0`, `multiQPochhammer` evaluates to `1`. -/
@[simp, grind =] theorem multiQPochhammer_zero {m : ℕ} (a : Fin m → R) (q : R) :
    multiQPochhammer a q 0 = 1 := by simp [multiQPochhammer_def]

/-- Over an empty parameter tuple, `multiQPochhammer` evaluates to `1`. -/
@[simp, grind =] theorem multiQPochhammer_empty (a : Fin 0 → R) (q : R) (n : ℕ) :
    multiQPochhammer a q n = 1 := by simp [multiQPochhammer_def]

/-- Step recurrence for `multiQPochhammer`. -/
theorem multiQPochhammer_succ {m : ℕ} (a : Fin m → R) (q : R) (n : ℕ) :
    multiQPochhammer a q (n + 1) = multiQPochhammer a q n * ∏ i, (1 - a i * q ^ n) := by
  simp only [multiQPochhammer_def, TauCeti.qPochhammer_succ, Finset.prod_mul_distrib]

/-- Cauchy's finite $q$-binomial expansion $(a; q)_n = \sum_{k = 0}^n \binom{n}{k}_q (-a)^k
q^{\binom{k}{2}}$. -/
theorem qPochhammer_eq_sum_qBinom (a q : R) (n : ℕ) :
    TauCeti.qPochhammer a q n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2) := by
  rw [QCalculus.qPochhammer_eq_sum_qBinom a q n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_eq_neg_one_mul a, mul_pow]; ring

end CommRing

/-- Infinite multi-parameter $q$-shifted factorial $\prod_i (a_i; q)_\infty$. -/
noncomputable def multiQPochhammerInf {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (a : Fin m → 𝕜) (q : 𝕜) : 𝕜 := ∏ i, TauCeti.qPochhammerInf (a i) q

/-- Defining product formula for `multiQPochhammerInf`. -/
theorem multiQPochhammerInf_def {𝕜 : Type*} [NormedField 𝕜] {m : ℕ} (a : Fin m → 𝕜) (q : 𝕜) :
    multiQPochhammerInf a q = ∏ i, TauCeti.qPochhammerInf (a i) q := by rfl

/-- Over an empty parameter tuple, `multiQPochhammerInf` evaluates to `1`. -/
@[simp, grind =] theorem multiQPochhammerInf_empty {𝕜 : Type*} [NormedField 𝕜]
    (a : Fin 0 → 𝕜) (q : 𝕜) : multiQPochhammerInf a q = 1 := by simp [multiQPochhammerInf_def]

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

/-- Addition identity $\binom{n + k}{2} = \binom{n}{2} + \binom{k}{2} + n k$ in $\mathbb{N}$. -/
theorem choose_two_add (n k : ℕ) : (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, choose_two_succ (n + k), ih, choose_two_succ k, Nat.mul_succ]; omega

/-- Integer quadratic binomial polynomial $\binom{m}{2} = m (m - 1) / 2$ for $m \in \mathbb{Z}$. -/
def intBinomTwo (m : ℤ) : ℤ := m * (m - 1) / 2

/-- Defining formula for `intBinomTwo`. -/
theorem intBinomTwo_def (m : ℤ) : intBinomTwo m = m * (m - 1) / 2 := by rfl

private lemma two_mul_intBinomTwo (m : ℤ) : 2 * intBinomTwo m = m * (m - 1) := by
  rw [intBinomTwo_def]
  have hdvd : (2 : ℤ) ∣ m * (m - 1) := by
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by ring⟩
  exact Int.mul_ediv_cancel' hdvd

/-- On natural numbers, `intBinomTwo` agrees with `Nat.choose n 2`. -/
@[simp, grind =] theorem intBinomTwo_natCast (n : ℕ) : intBinomTwo (n : ℤ) = (n.choose 2 : ℤ) := by
  have h1 := two_mul_intBinomTwo (n : ℤ)
  have h2 : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rcases n with _ | r
    · simp
    · have hnat : 2 * (r + 1).choose 2 = (r + 1) * r := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
      have hcast := congrArg (Nat.cast (R := ℤ)) hnat; push_cast at hcast ⊢; linarith
  omega

/-- Addition law $\binom{n + k}{2} = \binom{n}{2} + \binom{k}{2} + n k$ in $\mathbb{Z}$. -/
theorem intBinomTwo_add (n k : ℤ) :
    intBinomTwo (n + k) = intBinomTwo n + intBinomTwo k + n * k := by
  have h1 := two_mul_intBinomTwo (n + k); have h2 := two_mul_intBinomTwo n
  have h3 := two_mul_intBinomTwo k
  have h4 : (n + k) * (n + k - 1) = n * (n - 1) + k * (k - 1) + 2 * (n * k) := by ring
  omega

/-- Subtraction law $\binom{n - k}{2} = \binom{n}{2} + \binom{k}{2} + k (1 - n)$ in $\mathbb{Z}$. -/
theorem intBinomTwo_sub (n k : ℤ) :
    intBinomTwo (n - k) = intBinomTwo n + intBinomTwo k + k * (1 - n) := by
  have h1 := two_mul_intBinomTwo (n - k); have h2 := two_mul_intBinomTwo n
  have h3 := two_mul_intBinomTwo k
  have h4 : (n - k) * (n - k - 1) = n * (n - 1) + k * (k - 1) + 2 * (k * (1 - n)) := by ring
  omega

/-- Subtraction identity $\binom{n - k}{2} = \binom{n}{2} + \binom{k}{2} + k (1 - n)$ for
$k \le n$. -/
theorem choose_two_sub_nat {n k : ℕ} (hkn : k ≤ n) :
    (((n - k).choose 2 : ℕ) : ℤ) =
      (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  rw [← intBinomTwo_natCast, ← intBinomTwo_natCast, ← intBinomTwo_natCast, Nat.cast_sub hkn,
    intBinomTwo_sub]

end ShiftedFactorialsAndBinomTwo

/-! ### Complex-order generalized $q$-binomial coefficients -/

section GeneralizedQBinomial

/-- Complex-order generalized $q$-binomial coefficient
$\big(\prod_{j = 0}^{k - 1} (1 - q^{\alpha - j})\big) / (q; q)_k$. -/
noncomputable def genQBinom (q α : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (1 - q ^ (α - (j : ℂ)))) / TauCeti.qPochhammer q q k

/-- Defining quotient formula for `genQBinom`. -/
theorem genQBinom_def (q α : ℂ) (k : ℕ) :
    genQBinom q α k =
      (∏ j ∈ Finset.range k, (1 - q ^ (α - (j : ℂ)))) / TauCeti.qPochhammer q q k := by rfl

/-- At lower index `k = 0`, `genQBinom` equals `1`. -/
@[simp, grind =] theorem genQBinom_zero (q α : ℂ) : genQBinom q α 0 = 1 := by simp [genQBinom_def]

/-- At lower index `k = 1`, `genQBinom q α 1 = (1 - q ^ α) / (1 - q)`. -/
@[simp, grind =] theorem genQBinom_one (q α : ℂ) : genQBinom q α 1 = (1 - q ^ α) / (1 - q) := by
  simp [genQBinom_def]

/-- Step multiplicative recurrence for `genQBinom`. -/
theorem genQBinom_succ (q α : ℂ) (k : ℕ) :
    genQBinom q α (k + 1) =
      genQBinom q α k * ((1 - q ^ (α - (k : ℂ))) / (1 - q ^ (k + 1))) := by
  rw [genQBinom_def, genQBinom_def, Finset.prod_range_succ, TauCeti.qPochhammer_succ,
    ← pow_succ' q k, mul_div_mul_comm]

/-- Clearing the $(q; q)_k$ denominator in `genQBinom` when $(q; q)_k \ne 0$. -/
theorem genQBinom_mul_qPochhammer {q : ℂ} (α : ℂ) {k : ℕ} (hk : TauCeti.qPochhammer q q k ≠ 0) :
    genQBinom q α k * TauCeti.qPochhammer q q k =
      ∏ j ∈ Finset.range k, (1 - q ^ (α - (j : ℂ))) := div_mul_cancel₀ _ hk

private lemma prod_one_sub_cpow_natCast_sub (q : ℂ) {n k : ℕ} (hkn : k ≤ n) :
    (∏ j ∈ Finset.range k, (1 - q ^ ((n : ℂ) - (j : ℂ)))) =
      TauCeti.qPochhammer (q * q ^ (n - k)) q k := by
  rw [← Finset.prod_range_reflect (fun j ↦ 1 - q ^ ((n : ℂ) - (j : ℂ))) k,
    TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : (n : ℂ) - ((k - 1 - j : ℕ) : ℂ) = ((n - k + 1 + j : ℕ) : ℂ) := by
    rw [← Nat.cast_sub (by omega : k - 1 - j ≤ n), show n - (k - 1 - j) = n - k + 1 + j by omega]
  rw [hsub, Complex.cpow_natCast, show n - k + 1 + j = 1 + (n - k) + j by omega, pow_add, pow_add,
    pow_one]

/-- Natural-number upper-index specialization: for $\lVert q \rVert < 1$, `genQBinom q n k` agrees
with `QAnalogue.qBinom q n k`. -/
theorem genQBinom_natCast {q : ℂ} (hq : ‖q‖ < 1) (n k : ℕ) :
    genQBinom q (n : ℂ) k = QAnalogue.qBinom q n k := by
  rcases le_or_gt k n with hkn | hnk
  · have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have hqqnk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - k)
    have hadd : TauCeti.qPochhammer q q n =
        TauCeti.qPochhammer q q (n - k) * TauCeti.qPochhammer (q * q ^ (n - k)) q k := by
      conv_lhs => rw [show n = (n - k) + k by omega]
      exact TauCeti.qPochhammer_add q q (n - k) k
    rw [genQBinom_def, prod_one_sub_cpow_natCast_sub q hkn,
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkn, hadd]; field_simp [hqqk, hqqnk]
  · rw [QAnalogue.qBinom_eq_zero_of_lt q hnk, genQBinom_def,
      Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp), zero_div]

/-- Diagonal evaluation `genQBinom q k k = 1` whenever $(q; q)_k \ne 0$. -/
theorem genQBinom_natCast_self {q : ℂ} {k : ℕ} (hk : TauCeti.qPochhammer q q k ≠ 0) :
    genQBinom q (k : ℂ) k = 1 := by
  rw [genQBinom_def, prod_one_sub_cpow_natCast_sub q (le_refl k), Nat.sub_self, pow_zero,
    mul_one, div_self hk]

/-- Vanishing criterion: for $0 < q < 1$, `genQBinom (q : ℂ) α k = 0` iff $\exists j < k,
q^\alpha = q^j$. -/
theorem genQBinom_eq_zero_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) (k : ℕ) :
    genQBinom (q : ℂ) α k = 0 ↔ ∃ j < k, (q : ℂ) ^ α = (q : ℂ) ^ j := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hden := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm k
  rw [genQBinom_def, div_eq_zero_iff, or_iff_left hden, Finset.prod_eq_zero_iff]
  refine exists_congr fun j ↦ ?_; rw [Finset.mem_range]
  exact and_congr_right fun _ ↦ by
    rw [sub_eq_zero, eq_comm, Complex.cpow_sub α (j : ℂ) hq_ne, Complex.cpow_natCast,
      div_eq_one_iff_eq (pow_ne_zero j hq_ne)]

/-- Nonvanishing of `genQBinom (q : ℂ) α k` when $0 < q < 1$ and $\forall n, q^\alpha \ne q^n$. -/
theorem genQBinom_ne_zero_of_forall {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℂ}
    (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n) (k : ℕ) : genQBinom (q : ℂ) α k ≠ 0 := by
  rw [Ne, genQBinom_eq_zero_iff hq0 hq1]; rintro ⟨j, _, hj⟩; exact hα j hj

private lemma prod_one_sub_cpow_add_one (q α : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range (k + 1), (1 - q ^ (α + 1 - (j : ℂ)))) =
      (1 - q ^ (α + 1)) * ∏ j ∈ Finset.range k, (1 - q ^ (α - (j : ℂ))) := by
  rw [Finset.prod_range_succ' _ k]; simp only [Nat.cast_zero, sub_zero, mul_comm]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by congr 2; push_cast; ring)

/-- First complex-order $q$-Pascal identity for `genQBinom`. -/
theorem genQBinom_add_one_succ {q : ℂ} (hq : q ≠ 0) (α : ℂ) {k : ℕ}
    (hk : TauCeti.qPochhammer q q (k + 1) ≠ 0) :
    genQBinom q (α + 1) (k + 1) =
      genQBinom q α (k + 1) + q ^ (α + 1 - ((k + 1 : ℕ) : ℂ)) * genQBinom q α k := by
  have hsucc := TauCeti.qPochhammer_succ q q k
  have hk0 : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hsucc ▸ hk)
  have h1q : 1 - q * q ^ k ≠ 0 := right_ne_zero_of_mul (hsucc ▸ hk)
  have hmul : q ^ (α - (k : ℂ)) * (q * q ^ k) = q ^ (α + 1) := by
    rw [← pow_succ' q k, ← Complex.cpow_natCast q (k + 1), ← Complex.cpow_add _ _ hq]
    congr 1; push_cast; ring
  rw [genQBinom_def, genQBinom_def, genQBinom_def, prod_one_sub_cpow_add_one,
    Finset.prod_range_succ _ k, hsucc, show α + 1 - ((k + 1 : ℕ) : ℂ) = α - (k : ℂ) by
      push_cast; ring]
  field_simp [hk0, h1q]; linear_combination (∏ j ∈ Finset.range k, (1 - q ^ (α - (j : ℂ)))) * hmul

/-- Second complex-order $q$-Pascal identity for `genQBinom`. -/
theorem genQBinom_add_one_succ' {q : ℂ} (hq : q ≠ 0) (α : ℂ) {k : ℕ}
    (hk : TauCeti.qPochhammer q q (k + 1) ≠ 0) :
    genQBinom q (α + 1) (k + 1) =
      q ^ (k + 1) * genQBinom q α (k + 1) + genQBinom q α k := by
  have hsucc := TauCeti.qPochhammer_succ q q k
  have hk0 : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hsucc ▸ hk)
  have h1q : 1 - q * q ^ k ≠ 0 := right_ne_zero_of_mul (hsucc ▸ hk)
  have hmul : (q * q ^ k) * q ^ (α - (k : ℂ)) = q ^ (α + 1) := by
    rw [← pow_succ' q k, ← Complex.cpow_natCast q (k + 1), ← Complex.cpow_add _ _ hq]
    congr 1; push_cast; ring
  rw [genQBinom_def, genQBinom_def, genQBinom_def, prod_one_sub_cpow_add_one,
    Finset.prod_range_succ _ k, hsucc, pow_succ' q k]
  field_simp [hk0, h1q]; linear_combination (∏ j ∈ Finset.range k, (1 - q ^ (α - (j : ℂ)))) * hmul

/-- Shift-absorption identity $(1 - q^{\alpha - k}) \begin{bmatrix} \alpha \\ k \end{bmatrix}_q =
(1 - q^\alpha) \begin{bmatrix} \alpha - 1 \\ k \end{bmatrix}_q$. -/
theorem mul_genQBinom_sub_cpow (q α : ℂ) (k : ℕ) :
    (1 - q ^ (α - (k : ℂ))) * genQBinom q α k = (1 - q ^ α) * genQBinom q (α - 1) k := by
  rw [genQBinom_def, genQBinom_def, mul_div_assoc', mul_div_assoc']; congr 1
  have h := prod_one_sub_cpow_add_one q (α - 1) k
  rw [sub_add_cancel] at h; rw [← h, Finset.prod_range_succ, mul_comm]

/-- Lower-index absorption identity $(1 - q^{k + 1}) \begin{bmatrix} \alpha \\ k + 1 \end{bmatrix}_q
= (1 - q^\alpha) \begin{bmatrix} \alpha - 1 \\ k \end{bmatrix}_q$ when $1 - q^{k + 1} \ne 0$. -/
theorem one_sub_pow_mul_genQBinom_succ {q : ℂ} (α : ℂ) {k : ℕ} (h1q : 1 - q ^ (k + 1) ≠ 0) :
    (1 - q ^ (k + 1)) * genQBinom q α (k + 1) = (1 - q ^ α) * genQBinom q (α - 1) k := by
  rw [genQBinom_succ, mul_comm (genQBinom q α k), ← mul_assoc, mul_div_cancel₀ _ h1q,
    mul_genQBinom_sub_cpow]

private lemma prod_range_pow_eq_choose_two (q : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, q ^ j) = q ^ (k.choose 2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, choose_two_succ, pow_add]

/-- Finite $q$-Pochhammer representation of `genQBinom` for $q \ne 0$. -/
theorem genQBinom_eq_qPochhammer_div {q : ℂ} (hq : q ≠ 0) (α : ℂ) (k : ℕ) :
    genQBinom q α k =
      TauCeti.qPochhammer (q ^ (-α)) q k / TauCeti.qPochhammer q q k *
        (-q ^ α) ^ k * (q ^ (k.choose 2))⁻¹ := by
  have hfac : ∀ j : ℕ,
      1 - q ^ (α - (j : ℂ)) = (1 - q ^ (-α) * q ^ j) * (-q ^ α) * (q ^ j)⁻¹ := fun j ↦ by
    have hqj : q ^ j * (q ^ j)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero j hq)
    have h1 : q ^ (-α) * q ^ α = 1 := by
      rw [← Complex.cpow_add _ _ hq, neg_add_cancel, Complex.cpow_zero]
    rw [Complex.cpow_sub _ _ hq, Complex.cpow_natCast, div_eq_mul_inv]
    linear_combination -hqj - q ^ j * (q ^ j)⁻¹ * h1
  rw [genQBinom_def, Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← TauCeti.qPochhammer_def,
    Finset.prod_const, Finset.card_range, prod_range_pow_eq_choose_two]; ring

/-- Upper-negation identity for `genQBinom` when $q \ne 0$. -/
theorem genQBinom_neg {q : ℂ} (hq : q ≠ 0) (α : ℂ) (k : ℕ) :
    genQBinom q (-α) k =
      genQBinom q (α + (k : ℂ) - 1) k * (-q ^ (-α)) ^ k * (q ^ (k.choose 2))⁻¹ := by
  have hrefl : (∏ j ∈ Finset.range k, (1 - q ^ (α + (j : ℂ)))) =
      ∏ j ∈ Finset.range k, (1 - q ^ ((α + (k : ℂ) - 1) - (j : ℂ))) := by
    rw [← Finset.prod_range_reflect (fun j ↦ 1 - q ^ (α + (j : ℂ))) k]
    refine Finset.prod_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have hsub : ((k - 1 - j : ℕ) : ℂ) = (k : ℂ) - 1 - (j : ℂ) := by
      rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    congr 2; rw [hsub]; ring
  have hfac : ∀ j : ℕ,
      1 - q ^ (-α - (j : ℂ)) = (1 - q ^ (α + (j : ℂ))) * (-q ^ (-α)) * (q ^ j)⁻¹ := fun j ↦ by
    have hqj : q ^ j * (q ^ j)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero j hq)
    have h1 : q ^ (α + (j : ℂ)) * q ^ (-α) = q ^ j := by
      rw [← Complex.cpow_add _ _ hq, show α + (j : ℂ) + -α = (j : ℂ) by ring, Complex.cpow_natCast]
    rw [Complex.cpow_sub _ _ hq, Complex.cpow_natCast, div_eq_mul_inv]
    linear_combination -hqj - (q ^ j)⁻¹ * h1
  rw [genQBinom_def, genQBinom_def, Finset.prod_congr rfl fun j _ ↦ hfac j,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hrefl,
    Finset.prod_const, Finset.card_range, prod_range_pow_eq_choose_two]; ring

/-- Evaluation $\begin{bmatrix} -1 \\ k \end{bmatrix}_q = (-1)^k q^{-\binom{k + 1}{2}}$ for
$q \ne 0$ and $(q; q)_k \ne 0$. -/
theorem genQBinom_neg_one {q : ℂ} (hq : q ≠ 0) {k : ℕ} (hk : TauCeti.qPochhammer q q k ≠ 0) :
    genQBinom q (-1) k = (-1 : ℂ) ^ k * (q ^ ((k + 1).choose 2))⁻¹ := by
  have h := genQBinom_neg hq 1 k
  rw [show (1 : ℂ) + (k : ℂ) - 1 = (k : ℂ) by ring, genQBinom_natCast_self hk, one_mul,
    Complex.cpow_neg_one, show -q⁻¹ = (-1 : ℂ) * q⁻¹ by ring, mul_pow, inv_pow] at h
  rw [h, choose_two_succ k, pow_add q (k.choose 2) k, mul_inv]; ring

end GeneralizedQBinomial

/-! ### Deformed basic hypergeometric series ${}_r\Phi_s$ -/

section DeformedBasicHypergeom

section NormedFieldDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $n$-th term of the $u$-deformed basic hypergeometric series ${}_r\Phi_s$. -/
noncomputable def deformedBasicHypergeomTerm {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) (n : ℕ) : 𝕜 := u ^ (n.choose 2) * QCalculus.basicHypergeomTerm a b q z n

/-- Defining formula for `deformedBasicHypergeomTerm`. -/
theorem deformedBasicHypergeomTerm_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) (n : ℕ) :
    deformedBasicHypergeomTerm a b q u z n =
      u ^ (n.choose 2) * QCalculus.basicHypergeomTerm a b q z n := by rfl

/-- Explicit expansion of `deformedBasicHypergeomTerm` in terms of `multiQPochhammer`. -/
theorem deformedBasicHypergeomTerm_eq_mul_multiQPochhammer {r s : ℕ} (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q u z : 𝕜) (n : ℕ) :
    deformedBasicHypergeomTerm a b q u z n =
      u ^ (n.choose 2) *
        (multiQPochhammer a q n / (TauCeti.qPochhammer q q n * multiQPochhammer b q n)) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((1 : ℤ) + s - r) * z ^ n := by
  rw [deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, multiQPochhammer_def,
    multiQPochhammer_def]; ring

/-- The $u$-deformed basic hypergeometric series ${}_r\Phi_s(a; b; q, u, z)$. -/
noncomputable def deformedBasicHypergeom {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) : 𝕜 := ∑' n : ℕ, deformedBasicHypergeomTerm a b q u z n

/-- Defining `tsum` formula for `deformedBasicHypergeom`. -/
theorem deformedBasicHypergeom_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q u z : 𝕜) :
    deformedBasicHypergeom a b q u z = ∑' n : ℕ, deformedBasicHypergeomTerm a b q u z n := by rfl

/-- At `n = 0`, `deformedBasicHypergeomTerm` evaluates to `1` (including at $u = 0$). -/
@[simp, grind =] theorem deformedBasicHypergeomTerm_zero {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) : deformedBasicHypergeomTerm a b q u z 0 = 1 := by
  simp [deformedBasicHypergeomTerm_def]

/-- Setting $u = 1$ in `deformedBasicHypergeomTerm` recovers `QCalculus.basicHypergeomTerm`. -/
@[simp, grind =] theorem deformedBasicHypergeomTerm_one_u {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) (n : ℕ) :
    deformedBasicHypergeomTerm a b q 1 z n = QCalculus.basicHypergeomTerm a b q z n := by
  simp [deformedBasicHypergeomTerm_def]

/-- Setting $u = 1$ in `deformedBasicHypergeom` recovers `QCalculus.basicHypergeom`. -/
@[simp, grind =] theorem deformedBasicHypergeom_one_u {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) : deformedBasicHypergeom a b q 1 z = QCalculus.basicHypergeom a b q z := by
  simp [deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]

/-- Termwise integer-power reduction ($u = q^m$) of ${}_{r + 1}\Phi_r$ to ${}_{r + 1}\phi_{r + m}$.
-/
theorem deformedBasicHypergeomTerm_pow_eq {r : ℕ} (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜)
    (q : 𝕜) (m : ℕ) (z : 𝕜) (n : ℕ) :
    deformedBasicHypergeomTerm a b q (q ^ m) z n =
      QCalculus.basicHypergeomTerm a (Fin.append b (fun _ : Fin m ↦ 0)) q ((-1 : 𝕜) ^ m * z) n := by
  rw [deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def]
  have hd1 : ((1 : ℤ) + (r : ℤ) - ((r + 1 : ℕ) : ℤ)) = 0 := by omega
  have hd2 : ((1 : ℤ) + ((r + m : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (m : ℤ) := by omega
  have hden : (∏ j : Fin (r + m), TauCeti.qPochhammer (Fin.append b (fun _ : Fin m ↦ 0) j) q n) =
      ∏ j : Fin r, TauCeti.qPochhammer (b j) q n := by
    rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
  have hsign : ((-1 : 𝕜) ^ n) ^ m * ((-1 : 𝕜) ^ m) ^ n = 1 := by
    rw [← pow_mul, ← pow_mul, mul_comm m n, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hd1, hd2, zpow_zero, mul_one, zpow_natCast, hden,
    mul_pow ((-1 : 𝕜) ^ n) (q ^ (n.choose 2)) m, mul_pow ((-1 : 𝕜) ^ m) z n,
    ← pow_mul q m (n.choose 2), ← pow_mul q (n.choose 2) m, mul_comm (n.choose 2) m]
  linear_combination
    ((∏ i, TauCeti.qPochhammer (a i) q n) /
      (TauCeti.qPochhammer q q n * ∏ j, TauCeti.qPochhammer (b j) q n)) *
      q ^ (m * n.choose 2) * z ^ n * hsign.symm

/-- Series reduction ($u = q^m$) of ${}_{r + 1}\Phi_r(a; b; q, q^m, z)$ to
${}_{r + 1}\phi_{r + m}(a; b, \mathbf{0}_m; q, (-1)^m z)$. -/
theorem deformedBasicHypergeom_pow_eq {r : ℕ} (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜)
    (q : 𝕜) (m : ℕ) (z : 𝕜) :
    deformedBasicHypergeom a b q (q ^ m) z =
      QCalculus.basicHypergeom a (Fin.append b (fun _ : Fin m ↦ 0)) q ((-1 : 𝕜) ^ m * z) :=
  tsum_congr (deformedBasicHypergeomTerm_pow_eq a b q m z)

end NormedFieldDefs

private lemma summable_real_pow_choose_two_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {R : ℝ} (hR : 0 ≤ R) : Summable fun k : ℕ ↦ ρ ^ (k.choose 2) * R ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * R) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const R
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hnn : 0 ≤ ρ ^ (k.choose 2) * R ^ k := mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hR k)
  have hnn1 : 0 ≤ ρ ^ ((k + 1).choose 2) * R ^ (k + 1) :=
    mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hR (k + 1))
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, choose_two_succ, pow_add, pow_succ]
  calc ρ ^ (k.choose 2) * ρ ^ k * (R ^ k * R)
      = (ρ ^ k * R) * (ρ ^ (k.choose 2) * R ^ k) := by ring
    _ ≤ (1 / 2) * (ρ ^ (k.choose 2) * R ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

private lemma differentiableOn_tsum_pow_of_summable {c : ℕ → ℂ} {R : ℝ}
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 R) := by
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ c n * w ^ n) (Metric.ball 0 R) :=
    fun n ↦ by fun_prop
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      ‖c n * w ^ n‖ ≤ ‖c n‖ * R ^ n := fun n w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (norm_nonneg _)
  exact Complex.differentiableOn_tsum_of_summable_norm hs hdiff Metric.isOpen_ball hbound

private lemma differentiableAt_deformed_of_summable {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (q u z : ℂ) {R : ℝ} (hR : 0 < R) (hz : ‖z‖ < R)
    (hsum : Summable fun n : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u (R : ℂ) n‖) :
    DifferentiableAt ℂ (fun w ↦ deformedBasicHypergeom a b q u w) z := by
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by rwa [Metric.mem_ball, dist_zero_right]
  have hsum' : Summable fun n : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u 1 n‖ * R ^ n :=
    hsum.congr fun n ↦ by
      simp only [deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, one_pow,
        mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]; ring
  have hfun : (fun w ↦ deformedBasicHypergeom a b q u w) =
      fun w ↦ ∑' n : ℕ, deformedBasicHypergeomTerm a b q u 1 n * w ^ n := by
    ext w; exact tsum_congr fun n ↦ by
      simp only [deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, one_pow,
        mul_one]; ring
  rw [hfun]
  exact (differentiableOn_tsum_pow_of_summable hsum').differentiableAt
    (Metric.isOpen_ball.mem_nhds hz_mem)

private lemma eventually_norm_qPochhammer_ratio_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)‖ ≤ C := by
  have hnum := tendsto_finsetProd Finset.univ fun i _ ↦ TauCeti.tendsto_qPochhammer hq (a i)
  have hden := (TauCeti.tendsto_qPochhammer hq q).mul
    (tendsto_finsetProd Finset.univ fun j _ ↦ TauCeti.tendsto_qPochhammer hq (b j))
  have hden_ne : TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ TauCeti.qPochhammerInf_ne_zero hq (hb j))
  set L := (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
    (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  filter_upwards [(hnum.div hden hden_ne).eventually (Metric.ball_mem_nhds L one_pos)] with k hk
  change dist _ L < 1 at hk; rw [dist_eq_norm, Pi.div_apply] at hk
  linarith [norm_le_norm_sub_add
    ((∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
      (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)) L]

private lemma norm_deformed_term {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q u z : 𝕜) (n : ℕ) :
    ‖deformedBasicHypergeomTerm a b q u z n‖ =
      ‖(∏ i, TauCeti.qPochhammer (a i) q n) /
        (TauCeti.qPochhammer q q n * ∏ j, TauCeti.qPochhammer (b j) q n)‖ *
        (‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r)) ^ (n.choose 2) * ‖z‖ ^ n := by
  let d : ℤ := (1 : ℤ) + s - r
  set Qn : 𝕜 := (∏ i, TauCeti.qPochhammer (a i) q n) /
    (TauCeti.qPochhammer q q n * ∏ j, TauCeti.qPochhammer (b j) q n)
  have hw : ‖u‖ ^ (n.choose 2) * ‖((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ d‖ =
      (‖u‖ * ‖q‖ ^ d) ^ (n.choose 2) := by
    rw [norm_zpow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      ← zpow_natCast ‖q‖ (n.choose 2), ← zpow_mul, mul_comm (n.choose 2 : ℤ) d, zpow_mul,
      zpow_natCast, ← mul_pow]
  rw [deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
  change ‖u ^ (n.choose 2) * (Qn * ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ d * z ^ n)‖ =
    ‖Qn‖ * (‖u‖ * ‖q‖ ^ d) ^ (n.choose 2) * ‖z‖ ^ n
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]; linear_combination ‖Qn‖ * ‖z‖ ^ n * hw

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Sub-threshold absolute summability of ${}_r\Phi_s$ for every $z$. -/
theorem summable_norm_deformedBasicHypergeomTerm_of_lt {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜}
    {q u : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u z n‖ := by
  obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_le a hq hb
  have hρ0 : 0 ≤ ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) :=
    mul_nonneg (norm_nonneg u) (zpow_nonneg (norm_nonneg q) _)
  refine Summable.of_norm_bounded_eventually
    ((summable_real_pow_choose_two_mul_pow hρ0 hu (norm_nonneg z)).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]; filter_upwards [hC] with n hn
  rw [norm_norm, norm_deformed_term, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (pow_nonneg hρ0 _)) (pow_nonneg (norm_nonneg z) n)

/-- Sub-threshold summability of ${}_r\Phi_s$ for every $z$ in a complete normed field. -/
theorem summable_deformedBasicHypergeomTerm_of_lt {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜}
    {q u : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) < 1) (z : 𝕜) :
    Summable (deformedBasicHypergeomTerm a b q u z) :=
  (summable_norm_deformedBasicHypergeomTerm_of_lt a hq hb hu z).of_norm

/-- Threshold absolute summability of ${}_r\Phi_s$ on $\lVert z \rVert < 1$. -/
theorem summable_norm_deformedBasicHypergeomTerm_of_eq {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜}
    {q u z : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) = 1) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u z n‖ := by
  obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_le a hq hb
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]; filter_upwards [hC] with n hn
  rw [norm_norm, norm_deformed_term, hu, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg z) n)

/-- Threshold summability of ${}_r\Phi_s$ for $\lVert z \rVert < 1$ in a complete normed field. -/
theorem summable_deformedBasicHypergeomTerm_of_eq {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜}
    {q u z : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) = 1) (hz : ‖z‖ < 1) :
    Summable (deformedBasicHypergeomTerm a b q u z) :=
  (summable_norm_deformedBasicHypergeomTerm_of_eq a hq hb hu hz).of_norm

end CompleteNormedField

/-- Entireness of ${}_r\Phi_s(a; b; q, u, \cdot)$ on $\mathbb{C}$ when
$\lVert u \rVert \lVert q \rVert^{1 + s - r} < 1$. -/
theorem differentiable_deformedBasicHypergeom_of_lt {r s : ℕ} (a : Fin r → ℂ) {b : Fin s → ℂ}
    {q u : ℂ} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) < 1) :
    Differentiable ℂ (fun z ↦ deformedBasicHypergeom a b q u z) := fun z ↦
  differentiableAt_deformed_of_summable a b q u z (R := ‖z‖ + 1) (by positivity) (by linarith)
    (summable_norm_deformedBasicHypergeomTerm_of_lt a hq hb hu _)

/-- Holomorphy of ${}_r\Phi_s(a; b; q, u, \cdot)$ on $\{z \in \mathbb{C} \mid \lVert z \rVert < 1\}$
at the threshold $\lVert u \rVert \lVert q \rVert^{1 + s - r} = 1$. -/
theorem differentiableOn_deformedBasicHypergeom_of_eq {r s : ℕ} (a : Fin r → ℂ) {b : Fin s → ℂ}
    {q u : ℂ} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r) = 1) :
    DifferentiableOn ℂ (fun z ↦ deformedBasicHypergeom a b q u z) {z : ℂ | ‖z‖ < 1} := by
  intro z hz; rw [Set.mem_ofPred_eq] at hz
  have hR : 0 < (‖z‖ + 1) / 2 := by positivity
  have hRn : ‖(((‖z‖ + 1) / 2 : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hR.le]; linarith
  exact (differentiableAt_deformed_of_summable a b q u z hR (by linarith)
    (summable_norm_deformedBasicHypergeomTerm_of_eq a hq hb hu hRn)).differentiableWithinAt

/-- Super-threshold divergence of ${}_r\Phi_s$ for $z \ne 0$ when
$1 < \lVert u \rVert \lVert q \rVert^{1 + s - r}$ and all $q$-Pochhammer factors are nonzero. -/
theorem not_summable_deformedBasicHypergeomTerm_of_gt {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    {a : Fin r → 𝕜} {b : Fin s → 𝕜} {q u z : 𝕜} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha : ∀ i : Fin r, ∀ k : ℕ, a i * q ^ k ≠ 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hu : 1 < ‖u‖ * ‖q‖ ^ ((1 : ℤ) + s - r)) (hz : z ≠ 0) :
    ¬ Summable (deformedBasicHypergeomTerm a b q u z) := by
  intro hs; let d : ℤ := (1 : ℤ) + s - r; set ρ : ℝ := ‖u‖ * ‖q‖ ^ d
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0, ρ] at hu; linarith
  have ht_pos : ∀ n : ℕ, 0 < ‖deformedBasicHypergeomTerm a b q u z n‖ := fun n ↦ by
    rw [norm_pos_iff, deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
    have hnum_ne : (∏ i, TauCeti.qPochhammer (a i) q n) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ ha i k
    have hden_ne : TauCeti.qPochhammer q q n * (∏ j, TauCeti.qPochhammer (b j) q n) ≠ 0 :=
      mul_ne_zero (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦
          TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb j k)
    have hbase_ne : (-1 : 𝕜) ^ n * q ^ (n.choose 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero _ hq_ne)
    exact mul_ne_zero (pow_ne_zero _ hu_ne)
      (mul_ne_zero (mul_ne_zero (div_ne_zero hnum_ne hden_ne) (zpow_ne_zero d hbase_ne))
        (pow_ne_zero n hz))
  have hqn := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1
  have hone : ∀ c : 𝕜, Filter.Tendsto (fun n : ℕ ↦ ‖1 - c * q ^ n‖) Filter.atTop (nhds 1) :=
    fun c ↦ by
      simpa only [mul_zero, sub_zero, norm_one] using
        ((tendsto_const_nhds (x := (1 : 𝕜))).sub (hqn.const_mul c)).norm
  have hdiv : Filter.Tendsto
      (fun n : ℕ ↦ (∏ i : Fin r, ‖1 - a i * q ^ n‖) /
        (‖1 - q * q ^ n‖ * ∏ j : Fin s, ‖1 - b j * q ^ n‖))
      Filter.atTop (nhds ((∏ _i : Fin r, (1 : ℝ)) / (1 * ∏ _j : Fin s, (1 : ℝ)))) :=
    (Filter.Tendsto.div (tendsto_finsetProd Finset.univ fun i _ ↦ hone (a i))
      ((hone q).mul (tendsto_finsetProd Finset.univ fun j _ ↦ hone (b j)))
      (by simp)).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [Finset.prod_const_one, mul_one, div_one] at hdiv
  have hgrow := Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr hz)
    (tendsto_pow_atTop_atTop_of_one_lt hu)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hdiv.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hgrow.eventually_ge_atTop (2 : ℝ)))
  have hmono : ∀ n ≥ N,
      ‖deformedBasicHypergeomTerm a b q u z N‖ ≤ ‖deformedBasicHypergeomTerm a b q u z n‖ := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      obtain ⟨hfac_k, hgrow_k⟩ := hN k hk; change (1 / 2 : ℝ) < _ at hfac_k
      have hratio : ‖deformedBasicHypergeomTerm a b q u z (k + 1)‖ =
          ‖deformedBasicHypergeomTerm a b q u z k‖ *
            (((∏ i : Fin r, ‖1 - a i * q ^ k‖) /
              (‖1 - q * q ^ k‖ * ∏ j : Fin s, ‖1 - b j * q ^ k‖)) * (ρ ^ k * ‖z‖)) := by
        rw [norm_deformed_term, norm_deformed_term]
        simp only [TauCeti.qPochhammer_succ, Finset.prod_mul_distrib, norm_div, norm_mul,
          norm_prod, choose_two_succ, pow_add, pow_succ ‖z‖ k]; ring
      exact ih.trans (hratio ▸ le_mul_of_one_le_right (ht_pos k).le (by nlinarith))
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u z n‖) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  exact not_lt_of_ge (ge_of_tendsto hzero (Filter.eventually_atTop.mpr ⟨N, hmono⟩)) (ht_pos N)

/-- Upper parameter tuple $(\sqrt{a_1}, -\sqrt{a_1}, \dots, \sqrt{a_{r + 1}}, -\sqrt{a_{r + 1}})$
for the half-integer reduction of ${}_{r + 1}\Phi_r$. -/
noncomputable def halfIntUpperParams {r : ℕ} (a : Fin (r + 1) → ℂ) : Fin (2 * r + 2) → ℂ :=
  fun k ↦
    let i : Fin (r + 1) := ⟨k.1 / 2, by omega⟩
    if k.1 % 2 = 0 then (a i) ^ (1 / 2 : ℂ) else -((a i) ^ (1 / 2 : ℂ))

/-- Defining formula for `halfIntUpperParams`. -/
theorem halfIntUpperParams_def {r : ℕ} (a : Fin (r + 1) → ℂ) (k : Fin (2 * r + 2)) :
    halfIntUpperParams a k =
      if k.1 % 2 = 0 then (a ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ)
      else -((a ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ)) := by rfl

/-- Lower parameter tuple $(\sqrt{b_1}, -\sqrt{b_1}, \dots, \sqrt{b_r}, -\sqrt{b_r}, -\sqrt{q},
\mathbf{0}_{2 m + 1})$ for the half-integer reduction of ${}_{r + 1}\Phi_r$. -/
noncomputable def halfIntLowerParams {r : ℕ} (b : Fin r → ℂ) (q : ℂ) (m : ℕ) :
    Fin (2 * (r + m) + 2) → ℂ :=
  fun k ↦
    if h : k.1 < 2 * r then
      let j : Fin r := ⟨k.1 / 2, by omega⟩
      if k.1 % 2 = 0 then (b j) ^ (1 / 2 : ℂ) else -((b j) ^ (1 / 2 : ℂ))
    else if k.1 = 2 * r then -(q ^ (1 / 2 : ℂ)) else 0

/-- Defining formula for `halfIntLowerParams`. -/
theorem halfIntLowerParams_def {r : ℕ} (b : Fin r → ℂ) (q : ℂ) (m : ℕ)
    (k : Fin (2 * (r + m) + 2)) :
    halfIntLowerParams b q m k =
      if h : k.1 < 2 * r then
        if k.1 % 2 = 0 then (b ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ)
        else -((b ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ))
      else if k.1 = 2 * r then -(q ^ (1 / 2 : ℂ)) else 0 := by rfl

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma prod_qPochhammer_paired_sqrt :
    ∀ {N : ℕ} (c : Fin N → ℂ) (q : ℂ) (n : ℕ),
      (∏ k : Fin (2 * N),
        TauCeti.qPochhammer
          (if k.1 % 2 = 0 then (c ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ)
            else -((c ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n) =
        ∏ i : Fin N, TauCeti.qPochhammer (c i) q n
  | 0, _, _, _ => by simp
  | N + 1, c, q, n => by
    let f : ℕ → ℂ := fun k ↦
      if h : k < 2 * (N + 1) then
        TauCeti.qPochhammer
          (if k % 2 = 0 then (c ⟨k / 2, by omega⟩) ^ (1 / 2 : ℂ)
            else -((c ⟨k / 2, by omega⟩) ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n else 1
    have hlhs : (∏ k : Fin (2 * (N + 1)),
          TauCeti.qPochhammer
            (if k.1 % 2 = 0 then (c ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ)
              else -((c ⟨k.1 / 2, by omega⟩) ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n) =
        ∏ k ∈ Finset.range (2 * N + 2), f k := by
      rw [show 2 * N + 2 = 2 * (N + 1) by omega, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [f, k.isLt]
    have hpref : (∏ k ∈ Finset.range (2 * N), f k) =
        ∏ i : Fin N, TauCeti.qPochhammer (c (Fin.castSucc i)) q n := by
      rw [← prod_qPochhammer_paired_sqrt (fun i : Fin N ↦ c (Fin.castSucc i)) q n,
        ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by
        simp [f, show k.1 < 2 * (N + 1) by omega, Fin.castSucc]
    have hf_even : f (2 * N) =
        TauCeti.qPochhammer ((c (Fin.last N)) ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) n := by
      simp [f, show 2 * N < 2 * (N + 1) by omega, show (2 * N) / 2 = N by omega,
        show (2 * N) % 2 = 0 by omega, Fin.last]
    have hf_odd : f (2 * N + 1) =
        TauCeti.qPochhammer (-((c (Fin.last N)) ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n := by
      simp [f, show 2 * N + 1 < 2 * (N + 1) by omega, show (2 * N + 1) / 2 = N by omega,
        show (2 * N + 1) % 2 = 1 by omega, Fin.last]
    rw [hlhs, Finset.prod_range_succ, Finset.prod_range_succ, hpref, hf_even, hf_odd, mul_assoc,
      ← QCalculus.qPochhammer_sq_sq, cpow_half_sq, cpow_half_sq, Fin.prod_univ_castSucc]

/-- Termwise half-integer-power reduction ($u = q^{m + 1/2}$) of ${}_{r + 1}\Phi_r$ to
${}_{2 r + 2}\phi_{2 (r + m) + 2}$ with base $q^{1/2}$ and argument $-z$. -/
theorem deformedBasicHypergeomTerm_half_int_eq {r : ℕ} (a : Fin (r + 1) → ℂ) (b : Fin r → ℂ)
    (q : ℂ) (m : ℕ) (z : ℂ) (n : ℕ) :
    deformedBasicHypergeomTerm a b q (q ^ ((m : ℂ) + 1 / 2)) z n =
      QCalculus.basicHypergeomTerm (halfIntUpperParams a) (halfIntLowerParams b q m)
        (q ^ (1 / 2 : ℂ)) (-z) n := by
  rw [deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def]
  have hd1 : ((1 : ℤ) + (r : ℤ) - ((r + 1 : ℕ) : ℤ)) = 0 := by omega
  have hd2 : ((1 : ℤ) + ((2 * (r + m) + 2 : ℕ) : ℤ) - ((2 * r + 2 : ℕ) : ℤ)) =
      ((2 * m + 1 : ℕ) : ℤ) := by omega
  have hup := prod_qPochhammer_paired_sqrt a q n
  have hlow : TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) n *
        (∏ k : Fin (2 * (r + m) + 2),
          TauCeti.qPochhammer (halfIntLowerParams b q m k) (q ^ (1 / 2 : ℂ)) n) =
      TauCeti.qPochhammer q q n * ∏ j : Fin r, TauCeti.qPochhammer (b j) q n := by
    let g : ℕ → ℂ := fun k ↦
      if h : k < 2 * (r + m) + 2 then
        TauCeti.qPochhammer (halfIntLowerParams b q m ⟨k, h⟩) (q ^ (1 / 2 : ℂ)) n else 1
    have h1 : (∏ k : Fin (2 * (r + m) + 2),
          TauCeti.qPochhammer (halfIntLowerParams b q m k) (q ^ (1 / 2 : ℂ)) n) =
        ∏ k ∈ Finset.range ((2 * r + 1) + (2 * m + 1)), g k := by
      rw [show (2 * r + 1) + (2 * m + 1) = 2 * (r + m) + 2 by omega, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [g, k.isLt]
    have htail : (∏ x ∈ Finset.range (2 * m + 1), g (2 * r + 1 + x)) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        rw [Finset.mem_range] at hx
        simp [g, show 2 * r + 1 + x < 2 * (r + m) + 2 by omega, halfIntLowerParams,
          show ¬ (2 * r + 1 + x < 2 * r) by omega, show 2 * r + 1 + x ≠ 2 * r by omega]
    have hmid : g (2 * r) = TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n := by
      simp [g, show 2 * r < 2 * (r + m) + 2 by omega, halfIntLowerParams]
    have hpref : (∏ k ∈ Finset.range (2 * r), g k) =
        ∏ j : Fin r, TauCeti.qPochhammer (b j) q n := by
      rw [← prod_qPochhammer_paired_sqrt b q n, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by
        simp [g, show k.1 < 2 * (r + m) + 2 by omega, halfIntLowerParams, k.isLt]
    have hsq : TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) n *
        TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n =
        TauCeti.qPochhammer q q n := by rw [← QCalculus.qPochhammer_sq_sq, cpow_half_sq]
    rw [h1, Finset.prod_range_add, htail, mul_one, Finset.prod_range_succ, hmid, hpref]
    linear_combination (∏ j : Fin r, TauCeti.qPochhammer (b j) q n) * hsq
  have hpow_q : ((q ^ (1 / 2 : ℂ)) ^ (n.choose 2)) ^ (2 * m + 1) =
      (q ^ ((m : ℂ) + 1 / 2)) ^ (n.choose 2) := by
    rw [← pow_mul, mul_comm (n.choose 2) (2 * m + 1), pow_mul, ← Complex.cpow_nat_mul]
    congr 2; push_cast; ring
  have hsign : ((-1 : ℂ) ^ n) ^ (2 * m + 1) * (-1 : ℂ) ^ n = 1 := by
    have hexp : ((-1 : ℂ) ^ n) ^ (2 * m + 1) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (2 * (n * (m + 1))) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hexp, pow_mul, neg_one_sq, one_pow]
  rw [hd1, hd2, zpow_zero, mul_one, zpow_natCast, show (∏ k : Fin (2 * r + 2),
      TauCeti.qPochhammer (halfIntUpperParams a k) (q ^ (1 / 2 : ℂ)) n) = _ from hup, hlow,
    mul_pow ((-1 : ℂ) ^ n) ((q ^ (1 / 2 : ℂ)) ^ (n.choose 2)) (2 * m + 1), hpow_q,
    show (-z) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [neg_eq_neg_one_mul z, mul_pow]]
  linear_combination
    ((∏ i, TauCeti.qPochhammer (a i) q n) /
      (TauCeti.qPochhammer q q n * ∏ j, TauCeti.qPochhammer (b j) q n)) *
      (q ^ ((m : ℂ) + 1 / 2)) ^ (n.choose 2) * z ^ n * hsign.symm

/-- Series half-integer-power reduction ($u = q^{m + 1/2}$) of ${}_{r + 1}\Phi_r$ to
${}_{2 r + 2}\phi_{2 (r + m) + 2}$ for all $z \in \mathbb{C}$. -/
theorem deformedBasicHypergeom_half_int_eq {r : ℕ} (a : Fin (r + 1) → ℂ) (b : Fin r → ℂ)
    (q : ℂ) (m : ℕ) (z : ℂ) :
    deformedBasicHypergeom a b q (q ^ ((m : ℂ) + 1 / 2)) z =
      QCalculus.basicHypergeom (halfIntUpperParams a) (halfIntLowerParams b q m)
        (q ^ (1 / 2 : ℂ)) (-z) :=
  tsum_congr (deformedBasicHypergeomTerm_half_int_eq a b q m z)

end DeformedBasicHypergeom

/-! ### Unnormalized Gasper--Rahman Jackson $q$-derivative -/

section JacksonDerivative

section NormedFieldOps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Unnormalized Gasper--Rahman Jackson $q$-derivative $D_q f(x) = (1 - q) (D_q^{\mathrm{norm}} f)
(x)$, equal to $(f(x) - f(q x)) / x$ for $x \ne 0$. -/
noncomputable def jacksonDiff (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 := (1 - q) * QCalculus.qDeriv q f x

/-- Defining formula for `jacksonDiff`. -/
theorem jacksonDiff_def (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    jacksonDiff q f x = (1 - q) * QCalculus.qDeriv q f x := by rfl

/-- Explicit difference-quotient formula $D_q f(x) = (f(x) - f(q x)) / x$ for $x \ne 0$. -/
theorem jacksonDiff_of_ne_zero {q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q f x = (f x - f (q * x)) / x := by
  rw [jacksonDiff_def, QCalculus.qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · field_simp [sub_ne_zero.mpr (Ne.symm hq)]

private lemma jacksonDiff_congr_ne_zero {q : 𝕜} (hq : q ≠ 0) {f₁ f₂ : 𝕜 → 𝕜}
    (h : ∀ y ≠ 0, f₁ y = f₂ y) {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q f₁ x = jacksonDiff q f₂ x := by
  rw [jacksonDiff_of_ne_zero hx, jacksonDiff_of_ne_zero hx, h x hx, h (q * x) (mul_ne_zero hq hx)]

/-- Additivity of `jacksonDiff` away from zero. -/
theorem jacksonDiff_add (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q (fun t ↦ f t + g t) x = jacksonDiff q f x + jacksonDiff q g x := by
  rw [jacksonDiff_def, QCalculus.qDeriv_add q f g hx, mul_add, ← jacksonDiff_def, ← jacksonDiff_def]

/-- Subtractivity of `jacksonDiff` away from zero. -/
theorem jacksonDiff_sub (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q (fun t ↦ f t - g t) x = jacksonDiff q f x - jacksonDiff q g x := by
  rw [jacksonDiff_def, QCalculus.qDeriv_sub q f g hx, mul_sub, ← jacksonDiff_def, ← jacksonDiff_def]

/-- Left scalar linearity of `jacksonDiff` away from zero. -/
theorem jacksonDiff_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q (fun t ↦ c * f t) x = c * jacksonDiff q f x := by
  rw [jacksonDiff_def, QCalculus.qDeriv_const_mul q c f hx, ← mul_assoc, mul_comm (1 - q) c,
    mul_assoc, ← jacksonDiff_def]

/-- Finite-sum linearity of `jacksonDiff` away from zero. -/
theorem jacksonDiff_fun_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜) {x : 𝕜}
    (hx : x ≠ 0) : jacksonDiff q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, jacksonDiff q (f i) x := by
  rw [jacksonDiff_def, QCalculus.qDeriv_fun_sum s q f hx, Finset.mul_sum]; rfl

/-- Product rule $D_q(f g)(x) = f(x) D_q g(x) + (D_q f)(x) g(q x)$ away from zero. -/
theorem jacksonDiff_mul (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q (fun t ↦ f t * g t) x =
      f x * jacksonDiff q g x + jacksonDiff q f x * g (q * x) := by
  rw [jacksonDiff_def, QCalculus.qDeriv_mul' q f g hx]; simp only [jacksonDiff_def]; ring

/-- Multiplicative scaling rule $D_q(t \mapsto f(c t))(x) = c (D_q f)(c x)$ away from zero. -/
theorem jacksonDiff_comp_mul_left (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    jacksonDiff q (fun t ↦ f (c * t)) x = c * jacksonDiff q f (c * x) := by
  rw [jacksonDiff_def, QCalculus.qDeriv_comp_mul_left q c f hx, ← mul_assoc, mul_comm (1 - q) c,
    mul_assoc, ← jacksonDiff_def]

/-- Iterated scaling rule $D_q^k(t \mapsto f(c t))(x) = c^k (D_q^k f)(c x)$ for $q \ne 0$ and
$x \ne 0$. -/
theorem jacksonDiff_iter_comp_mul_left {q : 𝕜} (hq : q ≠ 0) (c : 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) {x : 𝕜}
    (hx : x ≠ 0) :
    (jacksonDiff q)^[k] (fun t ↦ f (c * t)) x = c ^ k * (jacksonDiff q)^[k] f (c * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      jacksonDiff_congr_ne_zero hq (fun _ hy ↦ ih hy) hx,
      jacksonDiff_const_mul q (c ^ k) _ hx, jacksonDiff_comp_mul_left q c _ hx, pow_succ]; ring

/-- Pointwise-evaluated Jackson $q$-Leibniz rule for $q \ne 0$ and $x \ne 0$. -/
theorem jacksonDiff_iter_mul {q : 𝕜} (hq : q ≠ 0) (f g : 𝕜 → 𝕜) (n : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    (jacksonDiff q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (jacksonDiff q)^[k] f x *
          (jacksonDiff q)^[n - k] g (q ^ k * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', jacksonDiff_congr_ne_zero hq (fun _ hy ↦ ih hy) hx,
      jacksonDiff_fun_sum _ q _ hx]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        jacksonDiff q (fun t ↦ QAnalogue.qBinom q n k * (jacksonDiff q)^[k] f t *
            (jacksonDiff q)^[n - k] g (q ^ k * t)) x =
          q ^ k * QAnalogue.qBinom q n k * (jacksonDiff q)^[k] f x *
            (jacksonDiff q)^[n + 1 - k] g (q ^ k * x) +
          QAnalogue.qBinom q n k * (jacksonDiff q)^[k + 1] f x *
            (jacksonDiff q)^[n - k] g (q ^ (k + 1) * x) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      have h1 := jacksonDiff_const_mul q (QAnalogue.qBinom q n k)
        (fun t ↦ (jacksonDiff q)^[k] f t * (jacksonDiff q)^[n - k] g (q ^ k * t)) hx
      rw [show (fun t ↦ QAnalogue.qBinom q n k * (jacksonDiff q)^[k] f t *
            (jacksonDiff q)^[n - k] g (q ^ k * t)) =
          fun t ↦ QAnalogue.qBinom q n k *
            ((jacksonDiff q)^[k] f t * (jacksonDiff q)^[n - k] g (q ^ k * t)) by ext t; ring, h1,
        jacksonDiff_mul q ((jacksonDiff q)^[k] f)
          (fun t ↦ (jacksonDiff q)^[n - k] g (q ^ k * t)) hx,
        jacksonDiff_comp_mul_left q (q ^ k) ((jacksonDiff q)^[n - k] g) hx,
        ← Function.iterate_succ_apply' (jacksonDiff q) (n - k) g, Nat.succ_eq_add_one, ← hsub,
        ← Function.iterate_succ_apply' (jacksonDiff q) k f,
        show q ^ k * (q * x) = q ^ (k + 1) * x by rw [pow_succ]; ring]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsplit_lhs :
        (∑ k ∈ Finset.range (n + 1),
          q ^ k * QAnalogue.qBinom q n k * (jacksonDiff q)^[k] f x *
            (jacksonDiff q)^[n + 1 - k] g (q ^ k * x)) =
        (jacksonDiff q)^[0] f x * (jacksonDiff q)^[n + 1] g x +
        ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) * (jacksonDiff q)^[k + 1] f x *
            (jacksonDiff q)^[n - k] g (q ^ (k + 1) * x) := by
      rw [Finset.sum_range_succ' _ n]
      simp only [pow_zero, QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero]
      rw [add_comm]; congr 1
      rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, zero_mul, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ]
    rw [hsplit_lhs, Finset.sum_range_succ' _ (n + 1)]
    simp only [QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero, pow_zero]
    rw [add_comm _ ((jacksonDiff q)^[0] f x * _), add_assoc]; congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qBinom_succ_succ, Nat.succ_sub_succ]; ring

/-- Brace-notation Jackson $q$-Leibniz rule for $q \ne 0$ and $x \ne 0$. -/
theorem jacksonDiff_iter_mul_brace {q : 𝕜} (hq : q ≠ 0) (f g : 𝕜 → 𝕜) (n : ℕ) {x : 𝕜}
    (hx : x ≠ 0) :
    (jacksonDiff q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        q ^ ((k : ℤ) * ((k : ℤ) - (n : ℤ))) * QAnalogue.qBinom q n k *
          (jacksonDiff q)^[k] f x *
          (jacksonDiff q)^[n - k] (fun t ↦ g (q ^ k * t)) x := by
  rw [jacksonDiff_iter_mul hq f g n hx]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [jacksonDiff_iter_comp_mul_left hq (q ^ k) g (n - k) hx, ← pow_mul]
  have hcancel : q ^ ((k : ℤ) * ((k : ℤ) - (n : ℤ))) * q ^ (k * (n - k)) = 1 := by
    rw [← zpow_natCast q (k * (n - k)), ← zpow_add₀ hq,
      show (k : ℤ) * ((k : ℤ) - (n : ℤ)) + ((k * (n - k) : ℕ) : ℤ) = 0 by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n)]; ring, zpow_zero]
  linear_combination
    QAnalogue.qBinom q n k * (jacksonDiff q)^[k] f x * (jacksonDiff q)^[n - k] g (q ^ k * x) *
      hcancel.symm

/-- Mansour's finite-difference expansion of $D_q^k f(x)$ for $q \ne 0$ and $x \ne 0$. -/
theorem jacksonDiff_iter_eq_sum {q : 𝕜} (hq : q ≠ 0) (f : 𝕜 → 𝕜) (k : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    (jacksonDiff q)^[k] f x =
      (-1 : 𝕜) ^ k * (x ^ k)⁻¹ * (q ^ (k.choose 2))⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : 𝕜) ^ i * QAnalogue.qBinom q k i * q ^ (i.choose 2) * f (x * q ^ (k - i)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', jacksonDiff_of_ne_zero hx, ih hx, ih (mul_ne_zero hq hx)]
    set S₁ := ∑ i ∈ Finset.range (k + 1),
      (-1 : 𝕜) ^ i * QAnalogue.qBinom q k i * q ^ (i.choose 2) * f (x * q ^ (k - i))
    set S₂ := ∑ i ∈ Finset.range (k + 1),
      (-1 : 𝕜) ^ i * QAnalogue.qBinom q k i * q ^ (i.choose 2) * f (q * x * q ^ (k - i))
    have hpref :
        ((-1 : 𝕜) ^ k * (x ^ k)⁻¹ * (q ^ (k.choose 2))⁻¹ * S₁ -
          (-1 : 𝕜) ^ k * ((q * x) ^ k)⁻¹ * (q ^ (k.choose 2))⁻¹ * S₂) / x =
        (-1 : 𝕜) ^ (k + 1) * (x ^ (k + 1))⁻¹ * (q ^ ((k + 1).choose 2))⁻¹ *
          (S₂ - q ^ k * S₁) := by
      rw [choose_two_succ, pow_add q (k.choose 2) k, mul_inv, pow_succ x k, mul_inv,
        mul_pow q x k, mul_inv, pow_succ (-1 : 𝕜) k, div_eq_mul_inv]
      linear_combination -((-1 : 𝕜) ^ k * (x ^ k)⁻¹ * x⁻¹ * (q ^ (k.choose 2))⁻¹ * S₁) *
        inv_mul_cancel₀ (pow_ne_zero k hq)
    rw [hpref]; congr 1
    have hS₂ : S₂ = f (x * q ^ (k + 1)) +
        ∑ j ∈ Finset.range (k + 1),
          (-1 : 𝕜) ^ (j + 1) * QAnalogue.qBinom q k (j + 1) * q ^ ((j + 1).choose 2) *
            f (x * q ^ (k - j)) := by
      dsimp only [S₂]; rw [Finset.sum_range_succ' _ k]
      simp only [pow_zero, QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, one_mul,
        Nat.sub_zero, show q * x * q ^ k = x * q ^ (k + 1) by rw [pow_succ]; ring]
      rw [add_comm]; congr 1
      rw [Finset.sum_range_succ _ k, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self k),
        mul_zero, zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      rw [show q * x * q ^ (k - (j + 1)) = x * q ^ (k - j) by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring]
    have hS₁ : q ^ k * S₁ =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : 𝕜) ^ j * (q ^ (k - j) * QAnalogue.qBinom q k j) * q ^ ((j + 1).choose 2) *
            f (x * q ^ (k - j)) := by
      dsimp only [S₁]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hexp : k + j.choose 2 = (k - j) + (j + 1).choose 2 := by rw [choose_two_succ]; omega
      calc q ^ k * ((-1 : 𝕜) ^ j * QAnalogue.qBinom q k j * q ^ (j.choose 2) * f (x * q ^ (k - j)))
          = (-1 : 𝕜) ^ j * QAnalogue.qBinom q k j * (q ^ k * q ^ (j.choose 2)) *
              f (x * q ^ (k - j)) := by ring
        _ = (-1 : 𝕜) ^ j * (q ^ (k - j) * QAnalogue.qBinom q k j) * q ^ ((j + 1).choose 2) *
              f (x * q ^ (k - j)) := by rw [← pow_add, hexp, pow_add]; ring
    rw [hS₂, hS₁, Finset.sum_range_succ' _ (k + 1)]
    simp only [pow_zero, QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, one_mul, Nat.sub_zero,
      Nat.succ_sub_succ]
    rw [add_sub_assoc, add_comm (f (x * q ^ (k + 1)))]; congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [QAnalogue.qBinom_succ_succ', pow_succ (-1 : 𝕜) j]; ring

end NormedFieldOps

section FormalJacksonDiff

variable {R : Type*} [CommRing R]

/-- Formal Gasper--Rahman Jackson $q$-derivative on `R⟦X⟧`. -/
noncomputable def formalJacksonDiff (q : R) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ (1 - q ^ (k + 1)) * PowerSeries.coeff (k + 1) F

/-- Defining formula for `formalJacksonDiff`. -/
theorem formalJacksonDiff_def (q : R) (F : R⟦X⟧) :
    formalJacksonDiff q F =
      PowerSeries.mk fun k ↦ (1 - q ^ (k + 1)) * PowerSeries.coeff (k + 1) F := by rfl

/-- Coefficient formula for `formalJacksonDiff`. -/
@[simp, grind =] theorem coeff_formalJacksonDiff (q : R) (F : R⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j (formalJacksonDiff q F) = (1 - q ^ (j + 1)) * PowerSeries.coeff (j + 1) F :=
  PowerSeries.coeff_mk j _

/-- Iterated coefficient formula $[X^j] D_q^k F =
\big(\prod_{m = 0}^{k - 1} (1 - q^{j + 1 + m})\big) [X^{j + k}] F$. -/
theorem coeff_formalJacksonDiff_iter (q : R) (F : R⟦X⟧) (k j : ℕ) :
    PowerSeries.coeff j ((formalJacksonDiff q)^[k] F) =
      (∏ m ∈ Finset.range k, (1 - q ^ (j + 1 + m))) * PowerSeries.coeff (j + k) F := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_formalJacksonDiff, ih (j + 1),
      Finset.prod_range_succ' _ k, show j + 1 + k = j + (k + 1) by omega]
    simp only [add_zero, mul_comm (∏ x ∈ Finset.range k, _) (1 - q ^ (j + 1)), mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun m _ ↦ by rw [show j + 1 + 1 + m = j + 1 + (m + 1) by omega]

/-- Additivity of `formalJacksonDiff`. -/
theorem formalJacksonDiff_add (q : R) (F G : R⟦X⟧) :
    formalJacksonDiff q (F + G) = formalJacksonDiff q F + formalJacksonDiff q G := by
  ext j; simp [mul_add]

/-- Scalar linearity of `formalJacksonDiff`. -/
theorem formalJacksonDiff_smul (q c : R) (F : R⟦X⟧) :
    formalJacksonDiff q (c • F) = c • formalJacksonDiff q F := by ext j; simp [mul_left_comm]

/-- Scaling commutation of `formalJacksonDiff` with `PowerSeries.rescale`. -/
theorem formalJacksonDiff_rescale (q c : R) (F : R⟦X⟧) :
    formalJacksonDiff q (PowerSeries.rescale c F) =
      c • PowerSeries.rescale c (formalJacksonDiff q F) := by
  ext j
  simp only [coeff_formalJacksonDiff, PowerSeries.coeff_rescale, map_smul, smul_eq_mul, pow_succ]
  ring

end FormalJacksonDiff

/-- First-order Jackson $q$-derivative of $t \mapsto t^\beta$ for $0 < q$ and $x \ne 0$. -/
theorem jacksonDiff_cpow {q : ℝ} (hq : 0 < q) (β : ℂ) {x : ℂ} (hx : x ≠ 0) :
    jacksonDiff (q : ℂ) (fun t : ℂ ↦ t ^ β) x = (1 - (q : ℂ) ^ β) * x ^ (β - 1) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hmul : ((q : ℂ) * x) ^ β = (q : ℂ) ^ β * x ^ β := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hqC hx), Complex.log_ofReal_mul hq hx,
      Complex.ofReal_log hq.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hqC,
      ← Complex.cpow_def_of_ne_zero hx]
  rw [jacksonDiff_of_ne_zero hx, hmul, Complex.cpow_sub β 1 hx, Complex.cpow_one]; ring

/-- Iterated Jackson $q$-derivative of $t \mapsto t^\beta$ for $0 < q$, $q \ne 1$, and $x \ne 0$. -/
theorem jacksonDiff_iter_cpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (β : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    (jacksonDiff (q : ℂ))^[n] (fun t : ℂ ↦ t ^ β) x =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * genQBinom (q : ℂ) β n * x ^ (β - (n : ℂ)) := by
  have hqC_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hprod : ∀ m : ℕ, ∀ {y : ℂ}, y ≠ 0 →
      (jacksonDiff (q : ℂ))^[m] (fun t : ℂ ↦ t ^ β) y =
        (∏ j ∈ Finset.range m, (1 - (q : ℂ) ^ (β - (j : ℂ)))) * y ^ (β - (m : ℂ)) := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro y hy
      rw [Function.iterate_succ_apply', jacksonDiff_congr_ne_zero hqC_ne (fun _ hw ↦ ih hw) hy,
        jacksonDiff_const_mul _ _ _ hy, jacksonDiff_cpow hq (β - (m : ℂ)) hy,
        Finset.prod_range_succ, show β - (m : ℂ) - 1 = β - ((m + 1 : ℕ) : ℂ) by push_cast; ring]
      ring
  have hqqn : TauCeti.qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
    have hreal : q ^ (j + 1) = 1 := by
      have hcast : ((q ^ (j + 1) : ℝ) : ℂ) = 1 := by simpa [pow_succ'] using hj
      exact_mod_cast hcast
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact (pow_lt_one₀ hq.le hlt (Nat.succ_ne_zero j)).ne hreal
    · exact (one_lt_pow₀ hgt (Nat.succ_ne_zero j)).ne' hreal
  rw [hprod n hx, mul_comm (TauCeti.qPochhammer _ _ n), genQBinom_mul_qPochhammer β hqqn]

/-- First form of the negative-integer-power $q$-derivative identity ($0 < q$, $q \ne 1$,
$x \ne 0$). -/
theorem jacksonDiff_iter_zpow_neg_eq_genQBinom {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n k : ℕ)
    {x : ℂ} (hx : x ≠ 0) :
    (jacksonDiff (q : ℂ))^[n] (fun t : ℂ ↦ t ^ (-(k : ℤ))) x =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * genQBinom (q : ℂ) (-(k : ℂ)) n *
        x ^ (-(n : ℤ) - (k : ℤ)) := by
  have hfun : (fun t : ℂ ↦ t ^ (-(k : ℤ))) = fun t : ℂ ↦ t ^ (-(k : ℂ)) := by
    ext t; simpa using (Complex.cpow_intCast t (-(k : ℤ))).symm
  rw [hfun, jacksonDiff_iter_cpow hq hq1 n (-(k : ℂ)) hx]; congr 1
  rw [show -(k : ℂ) - (n : ℂ) = ((-(n : ℤ) - (k : ℤ) : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast]

/-- Second form of the negative-integer-power $q$-derivative identity ($0 < q < 1$, $1 \le k$,
$x \ne 0$). -/
theorem jacksonDiff_iter_zpow_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {x : ℂ} (hx : x ≠ 0) :
    (jacksonDiff (q : ℂ))^[n] (fun t : ℂ ↦ t ^ (-(k : ℤ))) x =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (-(k : ℤ) * (n : ℤ) - (n.choose 2 : ℤ)) *
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
        QAnalogue.qBinom (q : ℂ) (n + k - 1) n * x ^ (-(k : ℤ) - (n : ℤ)) := by
  have hqC_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  rw [jacksonDiff_iter_zpow_neg_eq_genQBinom hq0 hq1.ne n k hx, genQBinom_neg hqC_ne (k : ℂ) n]
  have hidx : (k : ℂ) + (n : ℂ) - 1 = ((n + k - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n + k)]; push_cast; ring
  have hpow : (-(q : ℂ) ^ (-(k : ℂ))) ^ n * ((q : ℂ) ^ (n.choose 2))⁻¹ =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (-(k : ℤ) * (n : ℤ) - (n.choose 2 : ℤ)) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast,
      show -((q : ℂ) ^ k)⁻¹ = (-1 : ℂ) * ((q : ℂ) ^ k)⁻¹ by ring, mul_pow, inv_pow, ← pow_mul,
      mul_assoc, ← mul_inv, ← pow_add, ← zpow_natCast (q : ℂ) (k * n + n.choose 2), ← zpow_neg]
    congr 2; push_cast; ring
  rw [hidx, genQBinom_natCast hq_norm (n + k - 1) n,
    show -(n : ℤ) - (k : ℤ) = -(k : ℤ) - (n : ℤ) by ring]
  linear_combination
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * QAnalogue.qBinom (q : ℂ) (n + k - 1) n *
      x ^ (-(k : ℤ) - (n : ℤ)) * hpow

end JacksonDerivative

/-! ### Ramanujan's two-variable partial theta function $\Theta(z, Q)$ -/

section PartialTheta

/-- Formal power series of Ramanujan's partial theta function $\sum_{k \ge 0} Q^{\binom{k}{2}} X^k$.
-/
def formalPartialTheta {R : Type*} [CommRing R] (Q : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ Q ^ (k.choose 2)

/-- Defining formula for `formalPartialTheta`. -/
theorem formalPartialTheta_def {R : Type*} [CommRing R] (Q : R) :
    formalPartialTheta Q = PowerSeries.mk fun k ↦ Q ^ (k.choose 2) := by rfl

/-- Coefficient evaluation $[X^k] \Theta(X, Q) = Q^{\binom{k}{2}}$. -/
@[simp, grind =] theorem coeff_formalPartialTheta {R : Type*} [CommRing R] (Q : R) (k : ℕ) :
    PowerSeries.coeff k (formalPartialTheta Q) = Q ^ (k.choose 2) := PowerSeries.coeff_mk k _

/-- Formal $Q$-shift functional equation $\Theta(X, Q) = 1 + X \Theta(Q X, Q)$ in `R⟦X⟧`. -/
theorem formalPartialTheta_eq_one_add_X_mul_rescale {R : Type*} [CommRing R] (Q : R) :
    formalPartialTheta Q = 1 + PowerSeries.X * PowerSeries.rescale Q (formalPartialTheta Q) := by
  ext n; rcases n with _ | k
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, choose_two_succ, pow_add, mul_comm]

section AnalyticPartialTheta

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $k$-th term $Q^{\binom{k}{2}} z^k$ of Ramanujan's partial theta series. -/
def partialThetaTerm (z Q : 𝕜) (k : ℕ) : 𝕜 := Q ^ (k.choose 2) * z ^ k

/-- Defining formula for `partialThetaTerm`. -/
theorem partialThetaTerm_def (z Q : 𝕜) (k : ℕ) :
    partialThetaTerm z Q k = Q ^ (k.choose 2) * z ^ k := by rfl

/-- At `k = 0`, `partialThetaTerm z Q 0 = 1`. -/
@[simp, grind =] theorem partialThetaTerm_zero (z Q : 𝕜) : partialThetaTerm z Q 0 = 1 := by
  simp [partialThetaTerm_def]

/-- Ramanujan's two-variable partial theta function $\Theta(z, Q) = \sum_{k \ge 0} Q^{\binom{k}{2}}
z^k$. -/
noncomputable def partialTheta (z Q : 𝕜) : 𝕜 := ∑' k : ℕ, partialThetaTerm z Q k

/-- Defining `tsum` formula for `partialTheta`. -/
theorem partialTheta_def (z Q : 𝕜) :
    partialTheta z Q = ∑' k : ℕ, partialThetaTerm z Q k := by rfl

/-- At $z = 0$, $\Theta(0, Q) = 1$ for every $Q$. -/
@[simp, grind =] theorem partialTheta_zero_left (Q : 𝕜) : partialTheta (0 : 𝕜) Q = 1 := by
  rw [partialTheta_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [partialThetaTerm_def, zero_pow hk]

/-- Absolute summability of Ramanujan's partial theta series for $\lVert Q \rVert < 1$. -/
theorem summable_norm_partialThetaTerm {Q : 𝕜} (hQ : ‖Q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖partialThetaTerm z Q k‖ :=
  (summable_real_pow_choose_two_mul_pow (norm_nonneg Q) hQ (norm_nonneg z)).congr fun k ↦ by
    simp [partialThetaTerm_def]

/-- Summability of Ramanujan's partial theta series for $\lVert Q \rVert < 1$ in a complete normed
field. -/
theorem summable_partialThetaTerm [CompleteSpace 𝕜] {Q : 𝕜} (hQ : ‖Q‖ < 1) (z : 𝕜) :
    Summable (partialThetaTerm z Q) := (summable_norm_partialThetaTerm hQ z).of_norm

/-- Uniform norm bound on $\lVert \Theta(z, Q) \rVert$ for $\lVert Q \rVert < 1$ and
$\lVert z \rVert \le R$. -/
theorem norm_partialTheta_le {z Q : 𝕜} (hQ : ‖Q‖ < 1) {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖partialTheta z Q‖ ≤ ∑' k : ℕ, ‖Q‖ ^ (k.choose 2) * R ^ k := by
  have hsum_z := summable_norm_partialThetaTerm hQ z
  have hsum_R := summable_real_pow_choose_two_mul_pow (norm_nonneg Q) hQ ((norm_nonneg z).trans hz)
  refine (norm_tsum_le_tsum_norm hsum_z).trans (hsum_z.tsum_le_tsum (fun k ↦ ?_) hsum_R)
  rw [partialThetaTerm_def, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (by positivity)

/-- Boundary geometric evaluation $\Theta(z, 1) = (1 - z)^{-1}$ for $\lVert z \rVert < 1$. -/
@[simp] theorem partialTheta_one_right {z : 𝕜} (hz : ‖z‖ < 1) :
    partialTheta z 1 = (1 - z)⁻¹ := by
  simp only [partialTheta_def, partialThetaTerm_def, one_pow, one_mul]
  exact tsum_geometric_of_norm_lt_one hz

/-- General summable form of $\Theta(z, Q) = 1 + z \Theta(Q z, Q)$. -/
theorem partialTheta_eq_one_add_mul_of_summable {z Q : 𝕜} (hs : Summable (partialThetaTerm z Q)) :
    partialTheta z Q = 1 + z * partialTheta (Q * z) Q := by
  rw [partialTheta_def, partialTheta_def, hs.tsum_eq_zero_add, partialThetaTerm_zero,
    ← tsum_mul_left]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [partialThetaTerm_def, partialThetaTerm_def, choose_two_succ, pow_add, pow_succ, mul_pow]; ring

/-- Analytic $Q$-shift functional equation $\Theta(z, Q) = 1 + z \Theta(Q z, Q)$ for
$\lVert Q \rVert < 1$ or $(Q = 1 \land \lVert z \rVert < 1)$. -/
theorem partialTheta_eq_one_add_mul [CompleteSpace 𝕜] {z Q : 𝕜}
    (h : ‖Q‖ < 1 ∨ (Q = 1 ∧ ‖z‖ < 1)) :
    partialTheta z Q = 1 + z * partialTheta (Q * z) Q := by
  refine partialTheta_eq_one_add_mul_of_summable ?_
  rcases h with hQ | ⟨rfl, hz⟩
  · exact summable_partialThetaTerm hQ z
  · exact (summable_geometric_of_norm_lt_one hz).congr fun k ↦ by simp [partialThetaTerm_def]

end AnalyticPartialTheta

/-- Entireness of $z \mapsto \Theta(z, Q)$ on $\mathbb{C}$ whenever $\lVert Q \rVert < 1$. -/
theorem differentiable_partialTheta_left {Q : ℂ} (hQ : ‖Q‖ < 1) :
    Differentiable ℂ (fun z ↦ partialTheta z Q) := by
  intro z; let R : ℝ := ‖z‖ + 1
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  have hsum : Summable fun k : ℕ ↦ ‖Q ^ (k.choose 2)‖ * R ^ k := by
    simpa only [norm_pow] using
      summable_real_pow_choose_two_mul_pow (norm_nonneg Q) hQ (by positivity : 0 ≤ R)
  exact (differentiableOn_tsum_pow_of_summable hsum).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz_mem)

end PartialTheta

end Papers.arxiv_2607_19622
