module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "Some universal inequalities
   for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2604.11114v1,
   https://arxiv.org/abs/2604.11114v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11114.MainTheorems
public import PaperLib.Analysis.SpecialFunctions.BesselUpperBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Previous Universal Inequalities, Constant Comparisons, and Source Discrepancies
(`arXiv:2604.11114`)

Formalization of the Bessel-zero comparison, the constant and eigenvalue-bound comparisons against
preceding universal Dirichlet eigenvalue inequalities (Payne–Pólya–Weinberger, Yang,
Levitin–Parnovski, Ashbaugh–Benguria, and Cheng–Yang), the direct convex-domain corollaries
via `theorem1_1_explicit`, and the verified disproofs of typographical discrepancies in the
source manuscript, all proved under standard Lean axioms.

## Main declarations

* `watson_besselJOrderZero_upper`, `watson_besselJOrderZero_sq_upper`, and `thm1_1Const_gt`:
  Watson's upper bound `j_{ν, 1} < √(2 (ν + 1) (ν + 3))` for `ν > -1` and the lower bound
  `24 n⁴ < thm1_1Const n` for `n ≥ 1`.
* `thm1_1_weaker_than_uni2`, `thm1_1_weaker_than_uni2_lt`, `thm1_1_weaker_than_uni2_printed`,
  `thm1_1_weaker_than_uni2_printed_lt`, `thm1_1_weaker_than_uni2_convex`: comparison with the
  Payne–Pólya–Weinberger and Yang consecutive-eigenvalue bounds.
* `thm1_1_weaker_than_uni3`, `thm1_1_weaker_than_uni3_lt`, `thm1_1_weaker_than_uni3_convex`:
  comparison with Yang's second inequality.
* `thm1_1_weaker_than_uni4`, `thm1_1_weaker_than_uni4_lt`, `thm1_1_weaker_than_uni4_convex`:
  comparison with the Levitin–Parnovski bound.
* `thm1_1_weaker_than_uni5`, `thm1_1_weaker_than_uni5_eigenvalue`,
  `thm1_1_weaker_than_uni5_convex`: comparison with the Ashbaugh–Benguria bound.
* `thm1_1_weaker_than_uni6`, `thm1_1_weaker_than_uni6_lt`, `thm1_1_weaker_than_uni6_convex`:
  comparison with the asymptotic Cheng–Yang bound.
* `thm1_1_weaker_than_uni7`, `thm1_1_weaker_than_uni7_lt`, `thm1_1_weaker_than_uni7_convex`:
  comparison with the general Cheng–Yang bound.
* `ppw_one_div_n_false_on_unitSquare`, `not_ppw_uni1_universal`, `not_ppw_uni2_universal`,
  `uni7Line1`, `uni7Line2`, `uni7_line2_lt_line1_at_ten`, `uni7_line1_le_line2_false_at_ten`,
  `uni7_line1_le_line2_false_on_cube_ten`, `cheng_yang_printed_a_neg`:
  standard-axiom disproofs of the misprinted `1 / n` factor in the Payne–Pólya–Weinberger
  display, the missing `1 / n` factor in the Cheng–Yang display, and the sign/constant typo
  `2.2 - 4 log(...)` vs `2.24 log(...)`.
-/

public section

namespace Papers.arxiv_2604_11114

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace

/-! ### Bessel Zero Upper Bound and Universal Constant Lower Bound -/

section BesselAndConstantComparison

/-- **Watson's upper bound on the first positive Bessel zero**: for every real order `ν > -1`,
`j_{ν, 1} < √(2 (ν + 1) (ν + 3))`. -/
theorem watson_besselJOrderZero_upper {ν : ℝ} (hν : -1 < ν) :
    Real.besselJOrderZero ν 1 < Real.sqrt (2 * (ν + 1) * (ν + 3)) :=
  Real.besselJOrderZero_one_lt_sqrt_two_mul hν

/-- **Watson's squared upper bound on the first positive Bessel zero**: for every real order
`ν > -1`, `j_{ν, 1}^2 < 2 (ν + 1) (ν + 3)`. -/
theorem watson_besselJOrderZero_sq_upper {ν : ℝ} (hν : -1 < ν) :
    Real.besselJOrderZero ν 1 ^ 2 < 2 * (ν + 1) * (ν + 3) :=
  Real.besselJOrderZero_one_sq_lt_two_mul hν

/-- **Strict lower bound on the universal upper constant**: for every dimension `n ≥ 1`,
`24 n^4 < thm1_1Const n`. -/
theorem thm1_1Const_gt {n : ℕ} (hn : 1 ≤ n) :
    24 * (n : ℝ) ^ 4 < thm1_1Const n := by
  rw [thm1_1Const_def]
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hν : -1 < (n : ℝ) / 2 - 1 := by linarith
  have hlt := Real.two_mul_sqrt_lt_besselJOrderZero_one hν
  have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt ((n : ℝ) / 2 - 1 + 1) := by positivity
  have hsq :
      (2 * Real.sqrt ((n : ℝ) / 2 - 1 + 1)) ^ 2 <
        Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 :=
    pow_lt_pow_left₀ hlt hsqrt_nonneg two_ne_zero
  have hleft : (2 * Real.sqrt ((n : ℝ) / 2 - 1 + 1)) ^ 2 = 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [hleft] at hsq
  have hcoef_pos : 0 < 12 * (n : ℝ) ^ 3 := by positivity
  have hmul := mul_lt_mul_of_pos_left hsq hcoef_pos
  have heq : 12 * (n : ℝ) ^ 3 * (2 * (n : ℝ)) = 24 * (n : ℝ) ^ 4 := by ring
  rwa [heq] at hmul

end BesselAndConstantComparison

/-! ### Comparisons with Preceding Universal Inequalities -/

section PreviousUniversalComparisons

private theorem thm1_1Const_gt_24 {n : ℕ} (hn : 1 ≤ n) : (24 : ℝ) < thm1_1Const n := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_cast
  linarith [thm1_1Const_gt hn]

private theorem one_le_rpow_div_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    1 ≤ (b / a) ^ ((2 : ℝ) / (n : ℝ)) :=
  Real.one_le_rpow ((one_le_div ha).mpr hab) (by positivity)

private theorem uni2_factor_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 + 4 / (n : ℝ) <
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hfour_div : 4 / (n : ℝ) ≤ 4 := div_le_self (by norm_num) hn_cast
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrpow : 1 ≤ (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) :=
    one_le_rpow_div_of_le hk_pos (by linarith) n
  have hc_pos : 0 < thm1_1Const n := thm1_1Const_pos hn
  have h24 : (24 : ℝ) < thm1_1Const n := thm1_1Const_gt_24 hn
  have hmul : thm1_1Const n ≤
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) :=
    le_mul_of_one_le_right hc_pos.le hrpow
  linarith

/-- Strict comparison between the corrected Payne–Pólya–Weinberger / Yang multiplier
`1 + 4 / n` and the universal upper-bound factor `thm1_1Const n * ((k + 1) / k)^{2/n}`. -/
theorem thm1_1_weaker_than_uni2_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 4 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k <
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω k :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hk
  exact mul_lt_mul_of_pos_right (uni2_factor_lt hn hk) hlam

/-- Non-strict comparison between the corrected Payne–Pólya–Weinberger / Yang multiplier
`1 + 4 / n` and the universal upper-bound factor `thm1_1Const n * ((k + 1) / k)^{2/n}`. -/
theorem thm1_1_weaker_than_uni2 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 4 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k ≤
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k :=
  (thm1_1_weaker_than_uni2_lt hn hbd hne hk).le

/-- Strict comparison between the printed multiplier `1 + 1 / n` and the universal upper-bound
factor `thm1_1Const n * ((k + 1) / k)^{2/n}`. -/
theorem thm1_1_weaker_than_uni2_printed_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k <
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω k :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (1 + 1 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k ≤
      (1 + 4 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k := by
    refine mul_le_mul_of_nonneg_right ?_ hlam.le
    linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) hn_pos.le]
  exact hle.trans_lt (thm1_1_weaker_than_uni2_lt hn hbd hne hk)

/-- Non-strict comparison between the printed multiplier `1 + 1 / n` and the universal
upper-bound factor `thm1_1Const n * ((k + 1) / k)^{2/n}`. -/
theorem thm1_1_weaker_than_uni2_printed {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k ≤
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k :=
  (thm1_1_weaker_than_uni2_printed_lt hn hbd hne hk).le

/-- Direct convex-domain corollary pairing `theorem1_1_explicit` at consecutive indices
`k, k + 1` with the strict bound comparisons against `(1 + 4 / n) * λ_k` and
`(1 + 1 / n) * λ_k`. -/
theorem thm1_1_weaker_than_uni2_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue Ω (k + 1) ≤
        thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k ∧
      (1 + 4 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k <
        thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k ∧
      (1 + 1 / (n : ℝ)) * dirichletVariationalEigenvalue Ω k <
        thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k := by
  have hmain := theorem1_1_explicit hn hne hbd hconv hk (Nat.le_succ k)
  push_cast at hmain
  exact ⟨hmain, thm1_1_weaker_than_uni2_lt hn hbd hne hk,
    thm1_1_weaker_than_uni2_printed_lt hn hbd hne hk⟩

/-- Strict comparison between Yang's second inequality upper bound `(1 + 4 / n) * (1 / k) * ∑ λ_i`
and the universal upper bound `thm1_1Const n * ((k + 1) / k)^{2/n} * λ_k`. -/
theorem thm1_1_weaker_than_uni3_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 4 / (n : ℝ)) *
        ((1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω i) <
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k := by
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω i ≤
        ∑ _ ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω k :=
    Finset.sum_le_sum fun i hi ↦
      TauCeti.PDE.dirichletVariationalEigenvalue_mono hne (Finset.mem_Icc.mp hi).2
  have hcard : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  have hsum_eq :
      (∑ _ ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω k) =
        (k : ℝ) * dirichletVariationalEigenvalue Ω k := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have havg_le :
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω i ≤
        dirichletVariationalEigenvalue Ω k := by
    have hmul :=
      mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_eq) (by positivity : 0 ≤ 1 / (k : ℝ))
    have hrew : (1 / (k : ℝ)) * ((k : ℝ) * dirichletVariationalEigenvalue Ω k) =
        dirichletVariationalEigenvalue Ω k := by
      field_simp [hk_pos.ne']
    exact hmul.trans_eq hrew
  have hcoef : 0 ≤ 1 + 4 / (n : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left havg_le hcoef).trans_lt
    (thm1_1_weaker_than_uni2_lt hn hbd hne hk)

/-- Non-strict comparison between Yang's second inequality upper bound
`(1 + 4 / n) * (1 / k) * ∑ λ_i` and the universal upper bound
`thm1_1Const n * ((k + 1) / k)^{2/n} * λ_k`. -/
theorem thm1_1_weaker_than_uni3 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 4 / (n : ℝ)) *
        ((1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω i) ≤
      thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k :=
  (thm1_1_weaker_than_uni3_lt hn hbd hne hk).le

/-- Direct convex-domain corollary pairing `theorem1_1_explicit` at consecutive indices
`k, k + 1` with the strict comparison against Yang's second inequality upper bound. -/
theorem thm1_1_weaker_than_uni3_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue Ω (k + 1) ≤
        thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k ∧
      (1 + 4 / (n : ℝ)) *
          ((1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω i) <
        thm1_1Const n * (((k + 1 : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k := by
  have hmain := theorem1_1_explicit hn hne hbd hconv hk (Nat.le_succ k)
  push_cast at hmain
  exact ⟨hmain, thm1_1_weaker_than_uni3_lt hn hbd hne hk⟩

private theorem uni4_factor_lt {n i k : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hk : 1 ≤ k) :
    (4 + (n : ℝ)) / ((n : ℝ) - (i : ℝ) + 1) <
      thm1_1Const n * (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi_le : (i : ℝ) ≤ n := Nat.cast_le.mpr hin
  have hden : 1 ≤ (n : ℝ) - (i : ℝ) + 1 := by linarith
  have hfrac : (4 + (n : ℝ)) / ((n : ℝ) - (i : ℝ) + 1) ≤ 4 + (n : ℝ) :=
    div_le_self (by positivity) hden
  have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn_cast (by omega)
  have h4n : 4 + (n : ℝ) ≤ 5 * (n : ℝ) ^ 4 := by linarith
  have h24 : 5 * (n : ℝ) ^ 4 < 24 * (n : ℝ) ^ 4 := by
    have : 0 < (n : ℝ) ^ 4 := by positivity
    linarith
  have hc : 24 * (n : ℝ) ^ 4 < thm1_1Const n := thm1_1Const_gt hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hratio : 1 < ((i + k : ℝ) / (k : ℝ)) := (one_lt_div hk_pos).mpr (by linarith)
  have hexp : 0 < (2 : ℝ) / (n : ℝ) := div_pos two_pos hn_pos
  have hrpow : 1 < (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) :=
    Real.one_lt_rpow hratio hexp
  have hc_pos : 0 < thm1_1Const n := thm1_1Const_pos hn
  have hmul : thm1_1Const n <
      thm1_1Const n * (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) :=
    lt_mul_of_one_lt_right hc_pos hrpow
  linarith

/-- Strict comparison between the Levitin–Parnovski upper bound multiplier
`(4 + n) / (n - i + 1)` and the universal upper-bound factor
`thm1_1Const n * ((i + k) / k)^{2/n}` for `1 ≤ i ≤ n` and `k ≥ 1`. -/
theorem thm1_1_weaker_than_uni4_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {i k : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hk : 1 ≤ k) :
    ((4 + (n : ℝ)) / ((n : ℝ) - (i : ℝ) + 1)) * dirichletVariationalEigenvalue Ω k <
      thm1_1Const n * (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω k :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hk
  exact mul_lt_mul_of_pos_right (uni4_factor_lt hn hi1 hin hk) hlam

/-- Non-strict comparison between the Levitin–Parnovski upper bound multiplier
`(4 + n) / (n - i + 1)` and the universal upper-bound factor
`thm1_1Const n * ((i + k) / k)^{2/n}` for `1 ≤ i ≤ n` and `k ≥ 1`. -/
theorem thm1_1_weaker_than_uni4 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {i k : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hk : 1 ≤ k) :
    ((4 + (n : ℝ)) / ((n : ℝ) - (i : ℝ) + 1)) * dirichletVariationalEigenvalue Ω k ≤
      thm1_1Const n * (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω k :=
  (thm1_1_weaker_than_uni4_lt hn hbd hne hi1 hin hk).le

/-- Direct convex-domain corollary pairing `theorem1_1_explicit` at `k` and `i + k` with the
strict comparison against the Levitin–Parnovski bound for `1 ≤ i ≤ n` and `k ≥ 1`. -/
theorem thm1_1_weaker_than_uni4_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {i k : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue Ω (i + k) ≤
        thm1_1Const n * (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k ∧
      ((4 + (n : ℝ)) / ((n : ℝ) - (i : ℝ) + 1)) * dirichletVariationalEigenvalue Ω k <
        thm1_1Const n * (((i + k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω k := by
  have hmain := theorem1_1_explicit hn hne hbd hconv hk (Nat.le_add_left k i)
  push_cast at hmain
  exact ⟨hmain, thm1_1_weaker_than_uni4_lt hn hbd hne hi1 hin hk⟩

/-- Strict comparison between the Ashbaugh–Benguria ball eigenvalue ratio
`(j_{n/2, 1} / j_{n/2 - 1, 1})^2` and the universal upper-bound factor
`thm1_1Const n * (2 / 1)^{2/n}` for all `n ≥ 1`. -/
theorem thm1_1_weaker_than_uni5 {n : ℕ} (hn : 1 ≤ n) :
    (Real.besselJOrderZero ((n : ℝ) / 2) 1 / Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1) ^ 2 <
      thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum_lt :
      Real.besselJOrderZero ((n : ℝ) / 2) 1 ^ 2 <
        ((n : ℝ) + 2) * ((n : ℝ) + 6) / 2 := by
    have h := watson_besselJOrderZero_sq_upper (ν := (n : ℝ) / 2) (by linarith)
    have hrhs :
        2 * ((n : ℝ) / 2 + 1) * ((n : ℝ) / 2 + 3) = ((n : ℝ) + 2) * ((n : ℝ) + 6) / 2 := by
      ring
    rwa [hrhs] at h
  have hden_lt :
      2 * (n : ℝ) < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
    have h := Real.two_mul_sqrt_lt_besselJOrderZero_one (ν := (n : ℝ) / 2 - 1) (by linarith)
    have hsq := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    have hlhs : (2 * Real.sqrt ((n : ℝ) / 2 - 1 + 1)) ^ 2 = 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rwa [hlhs] at hsq
  have hden_pos : 0 < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by linarith
  have hnum'_pos : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 6) / 2 := by positivity
  have hdiv1 :
      Real.besselJOrderZero ((n : ℝ) / 2) 1 ^ 2 /
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 <
        (((n : ℝ) + 2) * ((n : ℝ) + 6) / 2) /
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 :=
    div_lt_div_of_pos_right hnum_lt hden_pos
  have hdiv2 :
      (((n : ℝ) + 2) * ((n : ℝ) + 6) / 2) /
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 <
        (((n : ℝ) + 2) * ((n : ℝ) + 6) / 2) / (2 * (n : ℝ)) :=
    div_lt_div_of_pos_left hnum'_pos (by positivity) hden_lt
  have hpoly : ((n : ℝ) + 2) * ((n : ℝ) + 6) ≤ 21 * (n : ℝ) ^ 2 := by
    have h2 : 2 ≤ 2 * (n : ℝ) := by linarith
    have h6 : 6 ≤ 6 * (n : ℝ) := by linarith
    have h12 : 12 ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
    have h8 : 8 * (n : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbound : (((n : ℝ) + 2) * ((n : ℝ) + 6) / 2) / (2 * (n : ℝ)) ≤ (21 / 4) * (n : ℝ) := by
    rw [div_div, div_le_iff₀ (by positivity : 0 < 2 * (2 * (n : ℝ)))]
    nlinarith
  have hn_le_n4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn_cast (by omega)
  have h21_lt : (21 / 4 : ℝ) * (n : ℝ) < 24 * (n : ℝ) ^ 4 := by
    have : 0 < (n : ℝ) ^ 4 := by positivity
    linarith
  have hc : 24 * (n : ℝ) ^ 4 < thm1_1Const n := thm1_1Const_gt hn
  have hrpow : 1 ≤ ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hc_pos : 0 < thm1_1Const n := thm1_1Const_pos hn
  have hmul : thm1_1Const n ≤ thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) :=
    le_mul_of_one_le_right hc_pos.le hrpow
  rw [div_pow]
  calc
    Real.besselJOrderZero ((n : ℝ) / 2) 1 ^ 2 / Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2
        < (((n : ℝ) + 2) * ((n : ℝ) + 6) / 2) / (2 * (n : ℝ)) := hdiv1.trans hdiv2
    _ ≤ (21 / 4) * (n : ℝ) := hbound
    _ < 24 * (n : ℝ) ^ 4 := h21_lt
    _ < thm1_1Const n := hc
    _ ≤ thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) := hmul

/-- Eigenvalue form of `thm1_1_weaker_than_uni5` on any bounded nonempty open domain `Ω ⊆ ℝ^n`.
-/
theorem thm1_1_weaker_than_uni5_eigenvalue {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    (Real.besselJOrderZero ((n : ℝ) / 2) 1 / Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1) ^ 2 *
        dirichletVariationalEigenvalue Ω 1 <
      thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue Ω 1 := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω 1 :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne le_rfl
  exact mul_lt_mul_of_pos_right (thm1_1_weaker_than_uni5 hn) hlam

/-- Direct convex-domain corollary pairing `theorem1_1_explicit` at `l = 1, k = 2` with the
strict comparison against the Ashbaugh–Benguria ratio bound. -/
theorem thm1_1_weaker_than_uni5_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    dirichletVariationalEigenvalue Ω 2 ≤
        thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω 1 ∧
      dirichletVariationalEigenvalue Ω 2 / dirichletVariationalEigenvalue Ω 1 ≤
        thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) ∧
      (Real.besselJOrderZero ((n : ℝ) / 2) 1 /
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1) ^ 2 <
        thm1_1Const n * ((2 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ)) := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω 1 :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne le_rfl
  have hmain := theorem1_1_explicit hn hne hbd hconv (k := 2) (l := 1) le_rfl (by omega)
  push_cast at hmain
  refine ⟨hmain, (div_le_iff₀ hlam).mpr hmain, thm1_1_weaker_than_uni5 hn⟩

private theorem uni6_factor_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) <
      thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) := by
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ (k + 1 : ℝ) / 1 := by linarith
  have hrpow_le : (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤ (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) :=
    Real.rpow_le_rpow hk_nonneg hk_le (by positivity)
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) / 1 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  have hrpow_pos : 0 < (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) :=
    Real.rpow_pos_of_pos hk1_pos _
  have h1_lt : (1 : ℝ) < thm1_1Const n := by linarith [thm1_1Const_gt_24 hn]
  have hlt := mul_lt_mul_of_pos_right h1_lt hrpow_pos
  rw [one_mul] at hlt
  exact hrpow_le.trans_lt hlt

/-- Strict comparison between the asymptotic Cheng–Yang bound `k^{2/n} * λ₁` and the universal
upper bound `thm1_1Const n * ((k + 1) / 1)^{2/n} * λ₁` for `n ≥ 1` and `k ≥ 1`. -/
theorem thm1_1_weaker_than_uni6_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * dirichletVariationalEigenvalue Ω 1 <
      thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω 1 := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω 1 :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne le_rfl
  exact mul_lt_mul_of_pos_right (uni6_factor_lt hn hk) hlam

/-- Non-strict comparison between the asymptotic Cheng–Yang bound `k^{2/n} * λ₁` and the
universal upper bound `thm1_1Const n * ((k + 1) / 1)^{2/n} * λ₁` for `n ≥ 1` and `k ≥ 1`. -/
theorem thm1_1_weaker_than_uni6 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * dirichletVariationalEigenvalue Ω 1 ≤
      thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω 1 :=
  (thm1_1_weaker_than_uni6_lt hn hbd hne hk).le

/-- Direct convex-domain corollary pairing `theorem1_1_explicit` at `l = 1, k + 1` with the
strict comparison against the asymptotic Cheng–Yang bound. -/
theorem thm1_1_weaker_than_uni6_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue Ω (k + 1) ≤
        thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω 1 ∧
      (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * dirichletVariationalEigenvalue Ω 1 <
        thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω 1 := by
  have hmain := theorem1_1_explicit hn hne hbd hconv le_rfl (by omega : 1 ≤ k + 1)
  push_cast at hmain
  exact ⟨hmain, thm1_1_weaker_than_uni6_lt hn hbd hne hk⟩

private theorem uni7_factor_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)))) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) <
      thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hleft_le : 2.64 / (n : ℝ) ≤ 2.64 := div_le_self (by norm_num) hn_cast
  have hdiv_le : ((n : ℝ) - 3) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  have hright_le : 2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)) ≤ 2.24 / 50 := by
    have : 0 ≤ (2.24 : ℝ) / 50 := by norm_num
    nlinarith
  have hcoef_lt :
      1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ))) < thm1_1Const n := by
    have hmax : max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ))) ≤ 2.64 :=
      max_le hleft_le (hright_le.trans (by norm_num))
    linarith [thm1_1Const_gt_24 hn]
  have hk1 : 1 ≤ k := by omega
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrpow_le : (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤ (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) :=
    Real.rpow_le_rpow hk_nonneg (by linarith) (by positivity)
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hrpow_k_pos : 0 < (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hk_pos_r _
  have hmul1 :
      (1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)))) *
          (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) <
        thm1_1Const n * (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) :=
    mul_lt_mul_of_pos_right hcoef_lt hrpow_k_pos
  have hmul2 :
      thm1_1Const n * (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hrpow_le (thm1_1Const_pos hn).le
  exact hmul1.trans_le hmul2

/-- Strict comparison between the general Cheng–Yang bound for `k ≥ 2` and the universal upper
bound `thm1_1Const n * ((k + 1) / 1)^{2/n} * λ₁`. -/
theorem thm1_1_weaker_than_uni7_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 2 ≤ k) :
    (1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)))) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * dirichletVariationalEigenvalue Ω 1 <
      thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω 1 := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω 1 :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne le_rfl
  exact mul_lt_mul_of_pos_right (uni7_factor_lt hn hk) hlam

/-- Non-strict comparison between the general Cheng–Yang bound for `k ≥ 2` and the universal
upper bound `thm1_1Const n * ((k + 1) / 1)^{2/n} * λ₁`. -/
theorem thm1_1_weaker_than_uni7 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 2 ≤ k) :
    (1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)))) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * dirichletVariationalEigenvalue Ω 1 ≤
      thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
        dirichletVariationalEigenvalue Ω 1 :=
  (thm1_1_weaker_than_uni7_lt hn hbd hne hk).le

/-- Direct convex-domain corollary pairing `theorem1_1_explicit` at `l = 1, k + 1` with the
strict comparison against the general Cheng–Yang bound for `k ≥ 2`. -/
theorem thm1_1_weaker_than_uni7_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k : ℕ} (hk : 2 ≤ k) :
    dirichletVariationalEigenvalue Ω (k + 1) ≤
        thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω 1 ∧
      (1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)))) *
          (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * dirichletVariationalEigenvalue Ω 1 <
        thm1_1Const n * (((k + 1 : ℝ) / 1) ^ ((2 : ℝ) / (n : ℝ))) *
          dirichletVariationalEigenvalue Ω 1 := by
  have hmain := theorem1_1_explicit hn hne hbd hconv le_rfl (by omega : 1 ≤ k + 1)
  push_cast at hmain
  exact ⟨hmain, thm1_1_weaker_than_uni7_lt hn hbd hne hk⟩

end PreviousUniversalComparisons

/-! ### Source Discrepancy Counterexamples -/

section SourceErrata

/-- Explicit verification that `unitSquareDomain` is nonempty, bounded, open, and convex in
`ℝ²`. -/
theorem unitSquareDomain_nonempty_isBounded_convex :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Convex ℝ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨theorem1_1_nonvacuity_unitSquareDomain.1, theorem1_1_nonvacuity_unitSquareDomain.2.1,
    theorem1_1_nonvacuity_unitSquareDomain.2.2.1⟩

/-- Disproof on the genuine bounded convex domain `unitSquareDomain = (0, 1)²` (`d = 2, k = 1`)
of the misprinted `1 / n` Payne–Pólya–Weinberger inequalities (which require `4 / n` instead of
`1 / n`): `λ₂ - λ₁ = 3π² > π² = (1 / 2) λ₁` and `λ₂ = 5π² > 3π² = (1 + 1 / 2) λ₁`. -/
theorem ppw_one_div_n_false_on_unitSquare :
    ¬ (dirichletVariationalEigenvalue unitSquareDomain 2 -
          dirichletVariationalEigenvalue unitSquareDomain 1 ≤
        (1 / (2 * 1 : ℝ)) * dirichletVariationalEigenvalue unitSquareDomain 1) ∧
      ¬ (dirichletVariationalEigenvalue unitSquareDomain 2 ≤
        (1 + 1 / (2 : ℝ)) * dirichletVariationalEigenvalue unitSquareDomain 1) := by
  rw [TauCeti.PDE.dirichletVariationalEigenvalue_unitSquareDomain_one,
    TauCeti.PDE.dirichletVariationalEigenvalue_unitSquareDomain_two]
  have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  constructor <;> intro h <;> linarith

/-- Universal refutation on bounded open convex domains in `ℝ²` of the misprinted `1 / (n k)`
Payne–Pólya–Weinberger sum inequality. -/
theorem not_ppw_uni1_universal :
    ¬ (∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        ∀ k : ℕ, 1 ≤ k →
          dirichletVariationalEigenvalue Ω (k + 1) - dirichletVariationalEigenvalue Ω k ≤
            (1 / ((2 : ℝ) * (k : ℝ))) *
              ∑ i ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Ω i) := by
  intro hall
  obtain ⟨hne, hbd, hconv⟩ := unitSquareDomain_nonempty_isBounded_convex
  have h := hall unitSquareDomain hne hbd hconv 1 le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one] at h
  exact ppw_one_div_n_false_on_unitSquare.1 h

/-- Universal refutation on bounded open convex domains in `ℝ²` of the misprinted `1 + 1 / n`
Payne–Pólya–Weinberger consecutive-eigenvalue inequality. -/
theorem not_ppw_uni2_universal :
    ¬ (∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        ∀ k : ℕ, 1 ≤ k →
          dirichletVariationalEigenvalue Ω (k + 1) ≤
            (1 + 1 / (2 : ℝ)) * dirichletVariationalEigenvalue Ω k) := by
  intro hall
  obtain ⟨hne, hbd, hconv⟩ := unitSquareDomain_nonempty_isBounded_convex
  have h := hall unitSquareDomain hne hbd hconv 1 le_rfl
  exact ppw_one_div_n_false_on_unitSquare.2 h

/-- Coefficient printed in the first line of the general Cheng–Yang chain, omitting the `1 / n`
factor in front of `2.24 * log(1 + (n - 3) / 50)`. -/
def uni7Line1 (n : ℕ) : ℝ :=
  1 + max (2.64 / (n : ℝ)) (2.24 * Real.log (1 + ((n : ℝ) - 3) / 50))

/-- Definitional expansion of `uni7Line1`. -/
theorem uni7Line1_def :
    uni7Line1 = fun n : ℕ ↦
      1 + max (2.64 / (n : ℝ)) (2.24 * Real.log (1 + ((n : ℝ) - 3) / 50)) := by
  rfl

/-- Pointwise evaluation of `uni7Line1`. -/
@[simp, grind =]
theorem uni7Line1_apply (n : ℕ) :
    uni7Line1 n = 1 + max (2.64 / (n : ℝ)) (2.24 * Real.log (1 + ((n : ℝ) - 3) / 50)) := by
  rfl

/-- Coefficient printed in the second line of the general Cheng–Yang chain. -/
def uni7Line2 (n : ℕ) : ℝ :=
  1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ)))

/-- Definitional expansion of `uni7Line2`. -/
theorem uni7Line2_def :
    uni7Line2 = fun n : ℕ ↦
      1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ))) := by
  rfl

/-- Pointwise evaluation of `uni7Line2`. -/
@[simp, grind =]
theorem uni7Line2_apply (n : ℕ) :
    uni7Line2 n = 1 + max (2.64 / (n : ℝ)) (2.24 / 50 * (((n : ℝ) - 3) / (n : ℝ))) := by
  rfl

/-- Strict reversal `uni7Line2 10 < uni7Line1 10` at dimension `n = 10`, caused by omitting the
`1 / n` factor in `uni7Line1`. -/
theorem uni7_line2_lt_line1_at_ten : uni7Line2 10 < uni7Line1 10 := by
  rw [uni7Line1_apply, uni7Line2_apply]
  have hlog : (7 / 57 : ℝ) ≤ Real.log (57 / 50) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 57 / 50)
    linarith
  have harg : (1 + (((10 : ℕ) : ℝ) - 3) / 50 : ℝ) = 57 / 50 := by norm_num
  rw [harg]
  have hmax2 :
      max (2.64 / ((10 : ℕ) : ℝ)) (2.24 / 50 * ((((10 : ℕ) : ℝ) - 3) / ((10 : ℕ) : ℝ))) =
        0.264 := by
    norm_num
  rw [hmax2]
  have hlt1 : 0.264 < 2.24 * Real.log (57 / 50) := by linarith
  have hlt_max : 0.264 < max (2.64 / ((10 : ℕ) : ℝ)) (2.24 * Real.log (57 / 50)) :=
    lt_max_of_lt_right hlt1
  linarith

/-- Disproof at `n = 10` of the claimed inequality `uni7Line1 n ≤ uni7Line2 n` in the Cheng–Yang
display. -/
theorem uni7_line1_le_line2_false_at_ten : ¬ (uni7Line1 10 ≤ uni7Line2 10) :=
  not_le_of_gt uni7_line2_lt_line1_at_ten

/-- Disproof on the genuine bounded convex domain `(-1, 1)^{10}` of the claimed inequality between
the two lines of the general Cheng–Yang display for every `k ≥ 1`. -/
theorem uni7_line1_le_line2_false_on_cube_ten {k : ℕ} (hk : 1 ≤ k) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 10)) := Convex.orthotopeOpen (fun _ : Fin 10 ↦ (1 : ℝ))
    (Ω : Set (EuclideanSpace ℝ (Fin 10))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 10))) ∧
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 10))) ∧
      ¬ (uni7Line1 10 * (k : ℝ) ^ ((2 : ℝ) / 10) * dirichletVariationalEigenvalue Ω 1 ≤
        uni7Line2 10 * (k : ℝ) ^ ((2 : ℝ) / 10) * dirichletVariationalEigenvalue Ω 1) := by
  intro Ω
  have hR : IsOpenOrthotope Ω := isOpenOrthotope_orthotopeOpen fun _ ↦ zero_lt_one
  refine ⟨hR.nonempty, hR.isBounded, hR.convex, ?_⟩
  have hlam : 0 < dirichletVariationalEigenvalue Ω 1 :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hR.isBounded hR.nonempty le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ ((2 : ℝ) / 10) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
  have hmul :
      uni7Line2 10 * (k : ℝ) ^ ((2 : ℝ) / 10) * dirichletVariationalEigenvalue Ω 1 <
        uni7Line1 10 * (k : ℝ) ^ ((2 : ℝ) / 10) * dirichletVariationalEigenvalue Ω 1 :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right uni7_line2_lt_line1_at_ten hk_pos) hlam
  exact not_le_of_gt hmul

/-- Refutation at `p = 103` showing that the printed upper bound `2.2 - 4 * log(1 + (p - 3) / 50)`
becomes strictly negative (resulting from a hyphen/sign misprint for `2.24 * log(...)`). -/
theorem cheng_yang_printed_a_neg :
    2.2 - 4 * Real.log (1 + ((103 : ℝ) - 3) / 50) < 0 := by
  have harg : (1 + ((103 : ℝ) - 3) / 50 : ℝ) = 3 := by norm_num
  rw [harg]
  have hlog : (2 / 3 : ℝ) ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  linarith

end SourceErrata

end

end Papers.arxiv_2604_11114
