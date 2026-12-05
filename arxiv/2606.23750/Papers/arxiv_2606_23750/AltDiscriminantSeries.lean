module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.HypergeometricIdentities
public import Papers.arxiv_2606_23750.CubicHelpers
public import Papers.arxiv_2606_23750.CubicSmallRoots
public import Papers.arxiv_2606_23750.DiscriminantSeriesCore
public import Papers.arxiv_2606_23750.DiscriminantSeriesOne
public import Papers.arxiv_2606_23750.FussCatalanRoots

import Mathlib.Topology.Order.IntermediateValue

/-!
# Alternative Discriminant Series (`G₀` in `ξ`, Appendix C)

This module formalizes Appendix C (`CC26_4.tex:1221-1376`) of S. R. Mane, *Power series for roots
of a trinomial and Kummer-like identities for higher order hypergeometric series*
(`arXiv:2606.23750`), under standard Lean axioms:

1. **Formal series `seriesG0` and open-disc root theorems (`CC26_4.tex:1221-1324, 1338-1342`)**:
   scale-factor constraint `altScalePoly n s = 0`, denominator `altDenom n s = (n - 1)(s + 1) + 1`,
   recurrence `gammaCoeff`, exact `implicitResidual = 0` identity, open-disc root equations over `ℝ`
   and `ℂ` for `x^n + p x + q = 0` (`Odd n ≥ 3`), and closed forms for `γ₁`, `γ₂` (all `n ≥ 2`),
   and `γ₃` at `n = 5`.
2. **Cubic identification `n = 3, s = 3` (`CC26_4.tex:1330-1335`)**: exact identity
   `seriesG0 ℝ 3 3 = PowerSeries.mk (ordinaryHypergeometricCoefficient (1/3) (2/3) (1/2))`,
   full unit-disc convergence `OnOpenDisc 1`, and equality `(3q/p) * G₀(χ̂) = cubicR0Prime p q`.
3. **Even-`n` obstruction (`CC26_4.tex:1368-1375`)**: for all even `n ≥ 2`, the unique real root
   of `s^n / (s + 1) = -n^n / (n - 1)^(n - 1)` is `s = -n / (n - 1)`, forcing `altDenom n s = 0`.
4. **Degree `n = 5, 7` scale factors (`CC26_4.tex:1251,1347,1357`)**: existence, uniqueness on
   `(0, ∞)`, minimal cubic for `s₅`, and certified enclosures for `s₅` and `s₇` (numeric and
   universal Erratum #6 refutations of the `_{n-1}F_{n-2}` postulate are in
   `AltDiscriminantRefutation`).
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

/-! ### Formal series `G₀`, constraint equation, and open-disc root theorems -/

section AltSeriesEngine

/-- Recurrence denominator `(n - 1) * (s + 1) + 1` (`CC26_4.tex:1310,1320`). -/
def altDenom {K : Type*} [Ring K] (n : ℕ) (s : K) : K :=
  ((n - 1 : ℕ) : K) * (s + 1) + 1

/-- Defining formula for `altDenom`. -/
theorem altDenom_def {K : Type*} [Ring K] (n : ℕ) (s : K) :
    altDenom n s = ((n - 1 : ℕ) : K) * (s + 1) + 1 := by
  rfl

/-- Expansion `n * s + n - s = altDenom n s` for `1 ≤ n` (`CC26_4.tex:1308-1310`). -/
theorem altDenom_eq_sub {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n) (s : K) :
    (n : K) * s + (n : K) - s = altDenom n s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [altDenom_def, Nat.add_sub_cancel]
  push_cast
  ring

/-- Odd-`n` scale-factor constraint `(n - 1) ^ (n - 1) * s ^ n - n ^ n * (s + 1)`
(`CC26_4.tex:1254`). -/
def altScalePoly {K : Type*} [CommRing K] (n : ℕ) (s : K) : K :=
  ((n - 1 : ℕ) : K) ^ (n - 1) * s ^ n - (n : K) ^ n * (s + 1)

/-- Definitional formula for `altScalePoly`. -/
theorem altScalePoly_def {K : Type*} [CommRing K] (n : ℕ) (s : K) :
    altScalePoly n s = ((n - 1 : ℕ) : K) ^ (n - 1) * s ^ n - (n : K) ^ n * (s + 1) := by
  rfl

/-- Equivalence between `s ^ n / (s + 1) = n ^ n / (n - 1) ^ (n - 1)` and `altScalePoly n s = 0`
(`CC26_4.tex:1248,1254`). -/
theorem altScalePoly_eq_zero_iff {K : Type*} [Field K] {n : ℕ} {s : K}
    (hn1 : ((n - 1 : ℕ) : K) ^ (n - 1) ≠ 0) (hs : s + 1 ≠ 0) :
    altScalePoly n s = 0 ↔ s ^ n / (s + 1) = (n : K) ^ n / ((n - 1 : ℕ) : K) ^ (n - 1) := by
  rw [altScalePoly_def, sub_eq_zero, div_eq_div_iff hs hn1]
  constructor <;> intro h <;> linear_combination h

/-- Unified constraint polynomial `((n - 1) ^ (n - 1)) * s ^ n + (-1) ^ n * n ^ n * (s + 1)`
matching `CC26_4.tex:1254` for odd `n` and `CC26_4.tex:1371` for even `n`. -/
def altScalePolySigned {K : Type*} [CommRing K] (n : ℕ) (s : K) : K :=
  ((n - 1 : ℕ) : K) ^ (n - 1) * s ^ n + (-1 : K) ^ n * (n : K) ^ n * (s + 1)

/-- For odd `n`, `altScalePolySigned n s = altScalePoly n s`. -/
theorem altScalePolySigned_odd {K : Type*} [CommRing K] {n : ℕ} (hn : Odd n) (s : K) :
    altScalePolySigned n s = altScalePoly n s := by
  rw [altScalePolySigned, altScalePoly_def, hn.neg_one_pow]
  ring

/-- For even `n`, `altScalePolySigned n s = ((n - 1) ^ (n - 1)) * s ^ n + n ^ n * (s + 1)`. -/
theorem altScalePolySigned_even {K : Type*} [CommRing K] {n : ℕ} (hn : Even n) (s : K) :
    altScalePolySigned n s = ((n - 1 : ℕ) : K) ^ (n - 1) * s ^ n + (n : K) ^ n * (s + 1) := by
  rw [altScalePolySigned, hn.neg_one_pow, one_mul]

/-- Recursive coefficients `γ_k` (`CC26_4.tex:1310,1320`) of the alternative discriminant series
`G₀(ξ) = 1 + ∑_{k=1}^∞ γ_k ξ^k`. -/
noncomputable def gammaCoeff {K : Type*} [Field K] (n : ℕ) (s : K) : ℕ → K
  | 0 => 1
  | 1 => (s + 1) / altDenom n s
  | k + 2 =>
    ((s + 1) / altDenom n s) *
      ((n : K) * gammaCoeff n s (k + 1) +
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then gammaCoeff n s m else 0) n (k + 1) -
        tailPowerCoeff (fun m ↦ if _ : m < k + 2 then gammaCoeff n s m else 0) n (k + 2))
termination_by k => k

/-- Value of `gammaCoeff` at `k = 0`. -/
@[simp] theorem gammaCoeff_zero {K : Type*} [Field K] (n : ℕ) (s : K) :
    gammaCoeff n s 0 = 1 := by
  rw [gammaCoeff]

/-- Value of `gammaCoeff` at `k = 1` (`CC26_4.tex:1310,1339`). -/
@[simp] theorem gammaCoeff_one {K : Type*} [Field K] (n : ℕ) (s : K) :
    gammaCoeff n s 1 = (s + 1) / altDenom n s := by
  rw [gammaCoeff]

/-- Recurrence relation for `gammaCoeff` at `k + 2` (`CC26_4.tex:1320`). -/
theorem gammaCoeff_add_two {K : Type*} [Field K] (n : ℕ) (s : K) (k : ℕ) :
    gammaCoeff n s (k + 2) =
      ((s + 1) / altDenom n s) *
        ((n : K) * gammaCoeff n s (k + 1) +
          tailPowerCoeff (gammaCoeff n s) n (k + 1) -
          tailPowerCoeff (gammaCoeff n s) n (k + 2)) := by
  rw [gammaCoeff]
  have h1 :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then gammaCoeff n s m else 0) n (k + 1) =
        tailPowerCoeff (gammaCoeff n s) n (k + 1) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [Nat.lt_trans hm (Nat.lt_succ_self (k + 1))]
  have h2 :
      tailPowerCoeff (fun m ↦ if _ : m < k + 2 then gammaCoeff n s m else 0) n (k + 2) =
        tailPowerCoeff (gammaCoeff n s) n (k + 2) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [hm]
  rw [h1, h2]

private lemma tailPowerCoeff_eq_choose_two {K : Type*} [CommRing K] (a : ℕ → K) (n : ℕ)
    (ha0 : a 0 = 1) (hn : 2 ≤ n) :
    tailPowerCoeff a n 2 = ((n.choose 2 : ℕ) : K) * a 1 ^ 2 := by
  rw [tailPowerCoeff_of_two_le a n (by omega),
    show truncPoly a 2 = Polynomial.C (a 0) + Polynomial.C (a 1) * Polynomial.X by
      rw [truncPoly_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one,
        pow_one],
    ha0, Polynomial.C_1, add_comm, add_pow]
  have hsum :
      ∑ j ∈ Finset.range (n + 1),
          (Polynomial.C (a 1) * Polynomial.X) ^ j * 1 ^ (n - j) *
            (n.choose j : Polynomial K) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((n.choose j : K) * a 1 ^ j) * Polynomial.X ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (Polynomial.C (a 1) * Polynomial.X) ^ j * 1 ^ (n - j) * (n.choose j : Polynomial K)
        = (Polynomial.C (a 1 ^ j) * Polynomial.X ^ j) * Polynomial.C (n.choose j : K) := by
          rw [mul_pow, one_pow, mul_one, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
      _ = Polynomial.C ((n.choose j : K) * a 1 ^ j) * Polynomial.X ^ j := by
          rw [mul_right_comm, ← map_mul, mul_comm (a 1 ^ j)]
  rw [hsum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single 2]
  · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
  · intro j _ hj
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, hj.symm, ↓reduceIte]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega : 2 < n + 1)) hmem

private lemma nat_choose_two_cast {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((n.choose 2 : ℕ) : K) = (n : K) * ((n : K) - 1) / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      rcases m with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
  have hC : (2 : K) * ((n.choose 2 : ℕ) : K) = (n : K) * ((n - 1 : ℕ) : K) := by
    exact_mod_cast h2
  have hsub : (n : K) * ((n - 1 : ℕ) : K) = (n : K) * ((n : K) - 1) := by
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [hsub] at hC
  exact eq_div_of_mul_eq (by norm_num) (by linear_combination hC)

/-- General closed form for `γ₂` (`CC26_4.tex:1341`):
`γ₂ = (γ₁ / 2) * (1 + s / altDenom n s) * (1 + 1 / altDenom n s)` for all `n ≥ 2`. -/
theorem gammaCoeff_two {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {s : K}
    (hd : altDenom n s ≠ 0) :
    gammaCoeff n s 2 =
      (gammaCoeff n s 1 / 2) * (1 + s / altDenom n s) * (1 + 1 / altDenom n s) := by
  rw [gammaCoeff_add_two, tailPowerCoeff_one, tailPowerCoeff_eq_choose_two _ n (gammaCoeff_zero n s)
    hn, nat_choose_two_cast n, gammaCoeff_one]
  have hn1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    simp
  have hd_eq : altDenom n s = ((n : K) - 1) * (s + 1) + 1 := by rw [altDenom_def, hn1]
  have h2 : (2 : K) ≠ 0 := by norm_num
  field_simp [hd, h2]
  rw [hd_eq]
  ring

/-- Explicit closed forms for `γ₁`, `γ₂`, and `γ₃` at `n = 5`. -/
theorem gammaCoeff_five_values {K : Type*} [Field K] [CharZero K] {s : K}
    (hd : altDenom (K := K) 5 s ≠ 0) :
    gammaCoeff 5 s 1 = (s + 1) / (4 * s + 5) ∧
      gammaCoeff 5 s 2 = 5 * (s + 1) ^ 2 * (2 * s + 3) / (4 * s + 5) ^ 3 ∧
      gammaCoeff 5 s 3 = 5 * (s + 1) ^ 3 * (24 * s ^ 2 + 72 * s + 55) / (4 * s + 5) ^ 5 := by
  have hd_eq : altDenom (K := K) 5 s = 4 * s + 5 := by
    rw [altDenom_def]
    norm_num
    ring
  have hd' : (4 * s + 5 : K) ≠ 0 := by rw [← hd_eq]; exact hd
  have hg1 : gammaCoeff 5 s 1 = (s + 1) / (4 * s + 5) := by
    rw [gammaCoeff_one, hd_eq]
  have hg2 : gammaCoeff 5 s 2 = 5 * (s + 1) ^ 2 * (2 * s + 3) / (4 * s + 5) ^ 3 := by
    rw [gammaCoeff_two (by omega) hd, hg1, hd_eq]
    have h1s : 1 + s / (4 * s + 5) = (5 * s + 5) / (4 * s + 5) := by
      rw [one_add_div hd']; ring
    have h11 : 1 + 1 / (4 * s + 5) = (4 * s + 6) / (4 * s + 5) := by
      rw [one_add_div hd']; ring
    rw [h1s, h11, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    simp only [← inv_pow]
    ring
  have hM2 : tailPowerCoeff (gammaCoeff (K := K) 5 s) 5 2 =
      10 * ((s + 1) / (4 * s + 5)) ^ 2 := by
    rw [tailPowerCoeff_eq_choose_two _ 5 (gammaCoeff_zero 5 s) (by omega), hg1,
      show (5 : ℕ).choose 2 = 10 by decide]
    norm_num
  have hM3 : tailPowerCoeff (gammaCoeff (K := K) 5 s) 5 3 =
      ((truncPoly (gammaCoeff (K := K) 5 s) 3) ^ 5).coeff 3 :=
    tailPowerCoeff_of_two_le _ 5 (by omega)
  have htrunc3 : truncPoly (gammaCoeff (K := K) 5 s) 3 =
      1 + Polynomial.C (gammaCoeff 5 s 1) * Polynomial.X +
        Polynomial.C (gammaCoeff 5 s 2) * Polynomial.X ^ 2 := by
    rw [truncPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [gammaCoeff_zero, add_assoc]
  have hM3_val : tailPowerCoeff (gammaCoeff (K := K) 5 s) 5 3 =
      10 * gammaCoeff 5 s 1 ^ 3 + 20 * gammaCoeff 5 s 1 * gammaCoeff 5 s 2 := by
    rw [hM3, htrunc3]
    set u : K := gammaCoeff 5 s 1
    set v : K := gammaCoeff 5 s 2
    have hexp :
        (1 + Polynomial.C u * Polynomial.X + Polynomial.C v * Polynomial.X ^ 2) ^ 5 =
          1 + Polynomial.C (5 * u) * Polynomial.X +
            Polynomial.C (10 * u ^ 2 + 5 * v) * Polynomial.X ^ 2 +
            Polynomial.C (10 * u ^ 3 + 20 * u * v) * Polynomial.X ^ 3 +
            Polynomial.X ^ 4 * (Polynomial.C (5 * u ^ 4 + 30 * u ^ 2 * v + 10 * v ^ 2) +
              Polynomial.C (u ^ 5 + 20 * u ^ 3 * v + 30 * u * v ^ 2) * Polynomial.X +
              Polynomial.C (5 * u ^ 4 * v + 30 * u ^ 2 * v ^ 2 + 10 * v ^ 3) *
                Polynomial.X ^ 2 +
              Polynomial.C (10 * u ^ 3 * v ^ 2 + 20 * u * v ^ 3) * Polynomial.X ^ 3 +
              Polynomial.C (10 * u ^ 2 * v ^ 3 + 5 * v ^ 4) * Polynomial.X ^ 4 +
              Polynomial.C (5 * u * v ^ 4) * Polynomial.X ^ 5 +
              Polynomial.C (v ^ 5) * Polynomial.X ^ 6) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul']
    norm_num
  refine ⟨hg1, hg2, ?_⟩
  rw [gammaCoeff_add_two 5 s 1, hM2, hM3_val, hg1, hg2, hd_eq]
  field_simp [hd']
  norm_num
  ring

/-- Over `ℝ`, for `0 < s`, `altDenom 5 s ≠ 0` and `gammaCoeff 5 s k > 0` for `k = 1, 2, 3`. -/
theorem gammaCoeff_five_pos {s : ℝ} (hs : 0 < s) :
    altDenom 5 s ≠ 0 ∧
      0 < gammaCoeff 5 s 1 ∧ 0 < gammaCoeff 5 s 2 ∧ 0 < gammaCoeff 5 s 3 := by
  have hd : altDenom (K := ℝ) 5 s ≠ 0 := by
    rw [altDenom_def]; norm_num; linarith
  obtain ⟨h1, h2, h3⟩ := gammaCoeff_five_values hd
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [h1]; positivity
  · rw [h2]; positivity
  · rw [h3]
    have hq : 0 < 24 * s ^ 2 + 72 * s + 55 := by positivity
    positivity

/-- Formal alternative discriminant power series `G₀(X) = ∑' k, γ_k X^k` (`CC26_4.tex:1233`). -/
noncomputable def seriesG0 (K : Type*) [Field K] (n : ℕ) (s : K) : K⟦X⟧ :=
  PowerSeries.mk (gammaCoeff n s)

/-- Defining formula for `seriesG0`. -/
theorem seriesG0_def (K : Type*) [Field K] (n : ℕ) (s : K) :
    seriesG0 K n s = PowerSeries.mk (gammaCoeff n s) := by
  rfl

/-- Coefficient of `X ^ k` in `seriesG0 K n s`. -/
@[simp] theorem coeff_seriesG0 {K : Type*} [Field K] (n : ℕ) (s : K) (k : ℕ) :
    PowerSeries.coeff k (seriesG0 K n s) = gammaCoeff n s k := by
  rw [seriesG0_def, PowerSeries.coeff_mk]

/-- Constant term of `seriesG0 K n s` is `1`. -/
@[simp] theorem constantCoeff_seriesG0 (K : Type*) [Field K] (n : ℕ) (s : K) :
    PowerSeries.constantCoeff (seriesG0 K n s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesG0, gammaCoeff_zero]

/-- Formal `implicitResidual = 0` identity satisfied by `T = seriesG0 K n s - 1`. -/
theorem implicitResidual_seriesG0_sub_one (K : Type*) [Field K] (n : ℕ) (s : K) :
    implicitResidual n ((s + 1) / altDenom n s) ((n : K) * ((s + 1) / altDenom n s))
      (-((s + 1) / altDenom n s)) ((s + 1) / altDenom n s) (seriesG0 K n s - 1) = 0 := by
  apply implicitResidual_eq_zero_of_coeff_eq
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_one]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 - 1 = m + 1 by omega]
    have hT0 : PowerSeries.constantCoeff (seriesG0 K n s - 1) = 0 := by simp
    rw [tailPowerCoeff_one_add hT0, tailPowerCoeff_one_add hT0]
    have hc1 : PowerSeries.coeff (m + 2) (seriesG0 K n s - 1) = gammaCoeff n s (m + 2) := by
      rw [map_sub, coeff_seriesG0, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hc2 : PowerSeries.coeff (m + 1) (seriesG0 K n s - 1) = gammaCoeff n s (m + 1) := by
      rw [map_sub, coeff_seriesG0, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    have hcongr2 :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG0 K n s - 1))
            n (m + 2) =
          tailPowerCoeff (gammaCoeff n s) n (m + 2) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    have hcongr1 :
        tailPowerCoeff (fun i ↦ if i = 0 then 1 else PowerSeries.coeff i (seriesG0 K n s - 1))
            n (m + 1) =
          tailPowerCoeff (gammaCoeff n s) n (m + 1) := by
      refine tailPowerCoeff_congr fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · simp [PowerSeries.coeff_one]
    rw [hc1, hc2, hcongr2, hcongr1, gammaCoeff_add_two]
    ring

/-- Open-disc analyticity and algebraic equation `(s + 1) * (ξ - 1) * y^n + s * y + 1 = 0` for
`seriesG0 ℝ n s` and its complexification (`1 ≤ n`, `altDenom n s ≠ 0`). -/
theorem seriesG0_onOpenDisc_and_residual {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hd : altDenom (K := ℝ) n s ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ (seriesG0 ℝ n s).OnOpenDisc R ∧
      (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).OnOpenDisc R ∧
      (∀ ξ : ℝ, |ξ| < R →
        (s + 1) * (ξ - 1) * (seriesG0 ℝ n s).evalAt ξ ^ n +
          s * (seriesG0 ℝ n s).evalAt ξ + 1 = 0) ∧
      (∀ ξ : ℂ, ‖ξ‖ < R →
        ((s : ℂ) + 1) * (ξ - 1) *
            (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ ^ n +
          (s : ℂ) * (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ + 1 = 0) := by
  have hT0 : PowerSeries.constantCoeff (seriesG0 ℝ n s - 1) = 0 := by simp
  obtain ⟨R, hR, _, h1Td, hCd, hreal, hcx⟩ :=
    exists_pos_radius_evalAt_implicit_eq_zero hT0 (implicitResidual_seriesG0_sub_one ℝ n s)
  rw [add_sub_cancel] at h1Td hCd
  refine ⟨R, hR, h1Td, hCd, ?_, ?_⟩
  · intro ξ hξ
    have h := hreal ξ hξ
    rw [add_sub_cancel] at h
    have hmul : altDenom (K := ℝ) n s *
        (((s + 1) / altDenom n s) * ξ +
          ((n : ℝ) * ((s + 1) / altDenom n s)) * (ξ * ((seriesG0 ℝ n s).evalAt ξ - 1)) +
          (-((s + 1) / altDenom n s) + ((s + 1) / altDenom n s) * ξ) *
            ((seriesG0 ℝ n s).evalAt ξ ^ n - 1 - (n : ℝ) * ((seriesG0 ℝ n s).evalAt ξ - 1)) -
          ((seriesG0 ℝ n s).evalAt ξ - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        altDenom (K := ℝ) n s *
            (((s + 1) / altDenom n s) * ξ +
              ((n : ℝ) * ((s + 1) / altDenom n s)) * (ξ * ((seriesG0 ℝ n s).evalAt ξ - 1)) +
              (-((s + 1) / altDenom n s) + ((s + 1) / altDenom n s) * ξ) *
                ((seriesG0 ℝ n s).evalAt ξ ^ n - 1 -
                  (n : ℝ) * ((seriesG0 ℝ n s).evalAt ξ - 1)) -
              ((seriesG0 ℝ n s).evalAt ξ - 1)) =
          (s + 1) * (ξ - 1) * (seriesG0 ℝ n s).evalAt ξ ^ n +
            s * (seriesG0 ℝ n s).evalAt ξ + 1 := by
      have had := altDenom_eq_sub hn s
      field_simp [hd]
      linear_combination ((seriesG0 ℝ n s).evalAt ξ - 1) * had
    exact hexp.symm.trans hmul
  · intro ξ hξ
    have h := hcx ξ hξ
    rw [add_sub_cancel] at h
    have hdC : ((altDenom (K := ℝ) n s : ℝ) : ℂ) = altDenom (K := ℂ) n (s : ℂ) := by
      rw [altDenom_def, altDenom_def]; push_cast; rfl
    have hdC_nz : altDenom (K := ℂ) n (s : ℂ) ≠ 0 := by
      rw [← hdC]; exact Complex.ofReal_ne_zero.mpr hd
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_natCast, hdC] at h
    have hmul : altDenom (K := ℂ) n (s : ℂ) *
        ((((s : ℂ) + 1) / altDenom n (s : ℂ)) * ξ +
          ((n : ℂ) * (((s : ℂ) + 1) / altDenom n (s : ℂ))) *
            (ξ * ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1)) +
          (-(((s : ℂ) + 1) / altDenom n (s : ℂ)) + (((s : ℂ) + 1) / altDenom n (s : ℂ)) * ξ) *
            ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ ^ n - 1 -
              (n : ℂ) *
                ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1)) -
          ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1)) = 0 := by
      rw [h, mul_zero]
    have hexp :
        altDenom (K := ℂ) n (s : ℂ) *
            ((((s : ℂ) + 1) / altDenom n (s : ℂ)) * ξ +
              ((n : ℂ) * (((s : ℂ) + 1) / altDenom n (s : ℂ))) *
                (ξ * ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1)) +
              (-(((s : ℂ) + 1) / altDenom n (s : ℂ)) + (((s : ℂ) + 1) / altDenom n (s : ℂ)) * ξ) *
                ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ ^ n - 1 -
                  (n : ℂ) *
                    ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1)) -
              ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1)) =
          ((s : ℂ) + 1) * (ξ - 1) *
              (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ ^ n +
            (s : ℂ) * (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ + 1 := by
      have had := altDenom_eq_sub hn (s : ℂ)
      field_simp [hdC_nz]
      linear_combination ((PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ - 1) * had
    exact hexp.symm.trans hmul

/-- For odd `n`, `chiHatParam n p q` coincides with `ξ = -D / ((n - 1)^(n - 1) * p^n)`
(`CC26_4.tex:1224`). -/
theorem chiHatParam_odd_eq {K : Type*} [Field K] {n : ℕ} (hn : Odd n) (p q : K) :
    chiHatParam n p q =
      -trinomialDiscriminant n p q / (((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n) := by
  rw [chiHatParam_def, hn.neg_one_pow, neg_one_mul, neg_mul, div_neg, neg_div]

/-- Algebraic identities (`CC26_4.tex:1259-1281`) under `Odd n` and `altScalePoly n s = 0`:
`T₀ = q * (s + 1) * ξ`, `(s * q / p)^n = q * (s + 1) * (ξ - 1)`, and
`q^n / p^n = q * (ξ - 1) * ((n - 1)^(n - 1) / n^n)`. -/
theorem alt_zeroth_term_and_pow_eq {K : Type*} [Field K] {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q s : K} (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0)
    (hs : altScalePoly n s = 0) :
    (s * q / p) ^ n + (s + 1) * q = q * (s + 1) * chiHatParam n p q ∧
      (s * q / p) ^ n = q * (s + 1) * (chiHatParam n p q - 1) ∧
      q ^ n / p ^ n =
        q * (chiHatParam n p q - 1) * (((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ n) := by
  have hs_pow : ((n - 1 : ℕ) : K) ^ (n - 1) * s ^ n = (n : K) ^ n * (s + 1) := by
    rw [altScalePoly_def, sub_eq_zero] at hs
    exact hs
  have hqp := signed_q_pow_div_p_pow_eq_chiHatParam hn hn0 (q := q) hden
  rw [hodd.neg_one_pow, neg_one_mul, neg_div] at hqp
  have hqp_pos : q ^ n / p ^ n = q * (chiHatParam n p q - 1) * discCoeff n := by
    linear_combination -hqp
  have hqp_rat : q ^ n / p ^ n =
      q * (chiHatParam n p q - 1) * (((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ n) := by
    simpa [discCoeff_def] using hqp_pos
  have hc1 : ((n - 1 : ℕ) : K) ^ (n - 1) ≠ 0 := left_ne_zero_of_mul hden
  have hnn : (n : K) ^ n ≠ 0 := pow_ne_zero n hn0
  have hspow : (s * q / p) ^ n = q * (s + 1) * (chiHatParam n p q - 1) := by
    calc
      (s * q / p) ^ n = s ^ n * (q ^ n / p ^ n) := by rw [mul_div_assoc, mul_pow, div_pow]
      _ = s ^ n * (q * (chiHatParam n p q - 1) * (((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ n)) := by
          rw [hqp_rat]
      _ = q * (chiHatParam n p q - 1) *
            ((((n - 1 : ℕ) : K) ^ (n - 1) * s ^ n) / (n : K) ^ n) := by
          field_simp [hnn]
      _ = q * (s + 1) * (chiHatParam n p q - 1) := by
          rw [hs_pow]
          field_simp [hnn]
  refine ⟨?_, hspow, hqp_rat⟩
  rw [hspow]
  ring

/-- Real trinomial root theorem for the alternative discriminant series `G₀` (`CC26_4.tex:1228`):
whenever `Odd n`, `3 ≤ n`, `altScalePoly n s = 0`, and `altDenom n s ≠ 0`, there is `R > 0` such
that `(s * q / p) * G₀(ξ)` solves `x^n + p x + q = 0` for all `p ≠ 0`, `|ξ| < R`. -/
theorem seriesG0_eval_trinomial_real {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) {s : ℝ}
    (hs : altScalePoly n s = 0) (hd : altDenom (K := ℝ) n s ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ (seriesG0 ℝ n s).OnOpenDisc R ∧
      ∀ {p q : ℝ}, p ≠ 0 → |chiHatParam n p q| < R →
        (trinomialPoly n p q).eval (s * q / p * (seriesG0 ℝ n s).evalAt (chiHatParam n p q)) =
          0 := by
  obtain ⟨R, hR, hdisc, _, hres, _⟩ := seriesG0_onOpenDisc_and_residual (by omega : 1 ≤ n) hd
  refine ⟨R, hR, hdisc, fun {p q} hp hξ ↦ ?_⟩
  have hden : ((n - 1 : ℕ) : ℝ) ^ (n - 1) * p ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero n hp)
  have hspow := (alt_zeroth_term_and_pow_eq hodd (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) (q := q) hden hs).2.1
  set ξ : ℝ := chiHatParam n p q
  set y : ℝ := (seriesG0 ℝ n s).evalAt ξ
  have hresξ := hres ξ hξ
  rw [trinomialPoly_eval]
  have hmul : (s * q / p * y) ^ n = (s * q / p) ^ n * y ^ n := mul_pow _ y n
  rw [hmul, hspow]
  have hcancel :
      q * (s + 1) * (ξ - 1) * y ^ n + p * (s * q / p * y) + q =
        q * ((s + 1) * (ξ - 1) * y ^ n + s * y + 1) := by
    field_simp [hp]
  rw [hcancel, hresξ, mul_zero]

/-- Complex trinomial root theorem for the alternative discriminant series `G₀`. -/
theorem seriesG0_eval_trinomial_complex {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) {s : ℝ}
    (hs : altScalePoly n s = 0) (hd : altDenom (K := ℝ) n s ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).OnOpenDisc R ∧
      ∀ {p q : ℂ}, p ≠ 0 → ‖chiHatParam n p q‖ < R →
        (trinomialPoly n p q).eval
          ((s : ℂ) * q / p *
            (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt (chiHatParam n p q)) =
          0 := by
  obtain ⟨R, hR, _, hdisc, _, hres⟩ := seriesG0_onOpenDisc_and_residual (by omega : 1 ≤ n) hd
  refine ⟨R, hR, hdisc, fun {p q} hp hξ ↦ ?_⟩
  have hden : ((n - 1 : ℕ) : ℂ) ^ (n - 1) * p ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero n hp)
  have hsC : altScalePoly (K := ℂ) n (s : ℂ) = 0 := by
    have h : ((altScalePoly n s : ℝ) : ℂ) = 0 := by rw [hs, Complex.ofReal_zero]
    rw [altScalePoly_def] at h ⊢
    push_cast at h
    exact h
  have hspow := (alt_zeroth_term_and_pow_eq hodd (by omega : 1 ≤ n)
    (Nat.cast_ne_zero.mpr (by omega)) (q := q) hden hsC).2.1
  set ξ : ℂ := chiHatParam n p q
  set y : ℂ := (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ n s)).evalAt ξ
  have hresξ := hres ξ hξ
  rw [trinomialPoly_eval]
  have hmul : ((s : ℂ) * q / p * y) ^ n = ((s : ℂ) * q / p) ^ n * y ^ n := mul_pow _ y n
  rw [hmul, hspow]
  have hcancel :
      q * ((s : ℂ) + 1) * (ξ - 1) * y ^ n + p * ((s : ℂ) * q / p * y) + q =
        q * (((s : ℂ) + 1) * (ξ - 1) * y ^ n + (s : ℂ) * y + 1) := by
    field_simp [hp]
  rw [hcancel, hresξ, mul_zero]

end AltSeriesEngine

/-! ### Cubic identification `n = 3, s = 3` (`CC26_4.tex:1330-1335`) -/

section CubicAltSeries

/-- Uniqueness of open-disc power series vanishing on a neighborhood of `0`. -/
theorem powerSeries_eq_zero_of_evalAt_eq_zero {P : ℝ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hP : P.OnOpenDisc r) (hzero : ∀ x : ℝ, |x| < r → P.evalAt x = 0) : P = 0 := by
  ext k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    set ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hρ_lt : |ρ| < r := by rw [abs_of_pos hρ]; dsimp only [ρ]; linarith
    have hs_abs : Summable fun m : ℕ ↦ |PowerSeries.coeff m P| * ρ ^ m := by
      simpa [Real.norm_eq_abs] using hP.summable_norm_coeff_mul_pow hρ_lt
    set S : ℝ := ∑' m : ℕ, |PowerSeries.coeff m P| * ρ ^ m
    have hS_nn : 0 ≤ S := tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hρ.le m)
    set x : ℝ := min (ρ / 2) (ρ ^ (k + 1) * |PowerSeries.coeff k P| / (2 * (S + 1)))
    have hck_pos : 0 < |PowerSeries.coeff k P| := abs_pos.mpr hne
    have hx_pos : 0 < x := lt_min (half_pos hρ) (by positivity)
    have hx_le_half : x ≤ ρ / 2 := min_le_left _ _
    have hx_lt_ρ : x < ρ := lt_of_le_of_lt hx_le_half (by dsimp only [ρ]; linarith)
    have hx_lt_r : |x| < r := by rw [abs_of_pos hx_pos]; dsimp only [ρ] at hx_lt_ρ; linarith
    have hhas : HasSum (fun m : ℕ ↦ PowerSeries.coeff m P * x ^ m) 0 := by
      have h := PowerSeries.OnOpenDisc.hasSum_evalAt hP
        (by simpa [Real.norm_eq_abs] using hx_lt_r : ‖x‖ < r)
      simpa [hzero x hx_lt_r] using h
    have hsub :
        HasSum (fun m : ℕ ↦ (if m = k then 0 else PowerSeries.coeff m P * x ^ m))
          (- (PowerSeries.coeff k P * x ^ k)) := by
      have hterm := hasSum_ite_eq k (PowerSeries.coeff k P * x ^ k)
      have hs := hhas.sub hterm
      have hfun :
          (fun m : ℕ ↦ PowerSeries.coeff m P * x ^ m -
            (if m = k then PowerSeries.coeff k P * x ^ k else 0)) =
            fun m : ℕ ↦ if m = k then 0 else PowerSeries.coeff m P * x ^ m := by
        ext m; by_cases hm : m = k <;> simp [hm]
      simpa [hfun] using hs
    have hnorm_le :
        |PowerSeries.coeff k P * x ^ k| ≤
          ∑' m : ℕ, (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) := by
      have hterm_le :
          ∀ m : ℕ, ‖(if m = k then 0 else PowerSeries.coeff m P * x ^ m)‖ ≤
            (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) := by
        intro m
        rcases lt_trichotomy m k with hlt | rfl | hgt
        · simp [hlt.ne, ih m hlt, hlt.le]
        · simp
        · simp [hgt.ne', not_le_of_gt hgt, Real.norm_eq_abs, abs_of_pos hx_pos]
      have hs_rhs :
          Summable fun m : ℕ ↦ (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) := by
        refine Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ ?_) hs_abs
        split_ifs
        · positivity
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_lt_ρ.le m) (abs_nonneg _)
      calc
        |PowerSeries.coeff k P * x ^ k| = ‖-(PowerSeries.coeff k P * x ^ k)‖ := by
            rw [norm_neg, Real.norm_eq_abs]
        _ = ‖∑' m : ℕ, (if m = k then 0 else PowerSeries.coeff m P * x ^ m)‖ := by
            rw [hsub.tsum_eq]
        _ ≤ ∑' m : ℕ, ‖if m = k then 0 else PowerSeries.coeff m P * x ^ m‖ :=
            norm_tsum_le_tsum_norm hsub.summable.norm
        _ ≤ ∑' m : ℕ, (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) :=
            hasSum_le hterm_le hsub.summable.norm.hasSum hs_rhs.hasSum
    have hratio_le :
        ∑' m : ℕ, (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) ≤
          (x / ρ) ^ (k + 1) * S := by
      have hs_rhs :
          Summable fun m : ℕ ↦ (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) := by
        refine Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ ?_) hs_abs
        split_ifs
        · positivity
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_lt_ρ.le m) (abs_nonneg _)
      have hterm_ratio :
          ∀ m : ℕ, (if m ≤ k then 0 else |PowerSeries.coeff m P| * x ^ m) ≤
            (x / ρ) ^ (k + 1) * (|PowerSeries.coeff m P| * ρ ^ m) := by
        intro m
        split_ifs with hm
        · positivity
        · have hk1 : k + 1 ≤ m := Nat.lt_of_not_ge hm
          have hpow : x ^ m = (x / ρ) ^ m * ρ ^ m := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hρ.ne')]
          have hdec : (x / ρ) ^ m ≤ (x / ρ) ^ (k + 1) :=
            pow_le_pow_of_le_one (div_nonneg hx_pos.le hρ.le)
              ((div_le_one hρ).mpr hx_lt_ρ.le) hk1
          rw [hpow]
          calc
            |PowerSeries.coeff m P| * ((x / ρ) ^ m * ρ ^ m)
              = (x / ρ) ^ m * (|PowerSeries.coeff m P| * ρ ^ m) := by ring
            _ ≤ (x / ρ) ^ (k + 1) * (|PowerSeries.coeff m P| * ρ ^ m) :=
                mul_le_mul_of_nonneg_right hdec (by positivity)
      exact hasSum_le hterm_ratio hs_rhs.hasSum
        (by simpa only [S, ← tsum_mul_left] using (hs_abs.mul_left ((x / ρ) ^ (k + 1))).hasSum)
    have hcomb : |PowerSeries.coeff k P| * x ^ k ≤ (x / ρ) ^ (k + 1) * S := by
      have h1 : |PowerSeries.coeff k P * x ^ k| = |PowerSeries.coeff k P| * x ^ k := by
        rw [abs_mul, abs_pow, abs_of_pos hx_pos]
      exact h1 ▸ hnorm_le.trans hratio_le
    have hx_bound : x ≤ ρ ^ (k + 1) * |PowerSeries.coeff k P| / (2 * (S + 1)) := min_le_right _ _
    have hdiv : |PowerSeries.coeff k P| ≤ (x / ρ ^ (k + 1)) * S := by
      have hxp : 0 < x ^ k := pow_pos hx_pos k
      have hrp : 0 < ρ ^ (k + 1) := pow_pos hρ (k + 1)
      have hpow_split : (x / ρ) ^ (k + 1) * S = x ^ k * ((x / ρ ^ (k + 1)) * S) := by
        rw [div_pow, pow_succ]
        field_simp [hrp.ne']
      rw [hpow_split] at hcomb
      exact (mul_le_mul_iff_right₀ hxp).mp (by simpa [mul_comm] using hcomb)
    have hcontra : |PowerSeries.coeff k P| ≤ |PowerSeries.coeff k P| / 2 := by
      have h1 : x / ρ ^ (k + 1) ≤ |PowerSeries.coeff k P| / (2 * (S + 1)) := by
        rw [div_le_div_iff₀ (pow_pos hρ (k + 1)) (by positivity)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (S + 1))).mp hx_bound
        linarith
      calc
        |PowerSeries.coeff k P| ≤ (x / ρ ^ (k + 1)) * S := hdiv
        _ ≤ (|PowerSeries.coeff k P| / (2 * (S + 1))) * S := mul_le_mul_of_nonneg_right h1 hS_nn
        _ ≤ (|PowerSeries.coeff k P| / (2 * (S + 1))) * (S + 1) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = |PowerSeries.coeff k P| / 2 := by field_simp [show (0 : ℝ) < S + 1 by linarith]
    linarith

private lemma ordinaryHypergeometricCoefficient_third_le_one (k : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) k ∧
      ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) k ≤ 1 := by
  induction k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k ih =>
    have hp12 : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) ≠ 0 := by
      have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [ascPochhammer_succ_eval]; positivity
      exact (hpos k).ne'
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hden : (1 / 2 : ℝ) + k ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hstep :
        ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) (k + 1) =
          ((1 / 3 : ℝ) + k) * ((2 / 3 : ℝ) + k) / (((1 / 2 : ℝ) + k) * (k + 1)) *
            ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) k := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      field_simp [hp12, hfac, hden, hk1]
    have hnum_nn : 0 ≤ ((1 / 3 : ℝ) + k) * ((2 / 3 : ℝ) + k) := by positivity
    have hden_pos : 0 < ((1 / 2 : ℝ) + k) * (k + 1) := by positivity
    have hfrac_le :
        ((1 / 3 : ℝ) + k) * ((2 / 3 : ℝ) + k) / (((1 / 2 : ℝ) + k) * (k + 1)) ≤ 1 := by
      rw [div_le_one hden_pos]
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    rw [hstep]
    refine ⟨mul_nonneg (div_nonneg hnum_nn hden_pos.le) ih.1, ?_⟩
    calc
      ((1 / 3 : ℝ) + k) * ((2 / 3 : ℝ) + k) / (((1 / 2 : ℝ) + k) * (k + 1)) *
          ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) k
        ≤ 1 * 1 := mul_le_mul hfrac_le ih.2 ih.1 zero_le_one
      _ = 1 := one_mul 1

/-- For `n = 3`, `s = 3` solves `altScalePoly 3 s = 0` with `altDenom 3 3 = 9 ≠ 0`
(`CC26_4.tex:1250,1330`). -/
theorem altScalePoly_three_three {K : Type*} [CommRing K] :
    altScalePoly (K := K) 3 3 = 0 := by
  rw [altScalePoly_def]
  norm_num

/-- `n = 3, s = 3` identification (`CC26_4.tex:1330-1335`): `seriesG0 ℝ 3 3` equals the formal
hypergeometric power series for `₂F₁(1/3, 2/3; 1/2; X)`. -/
theorem seriesG0_three_three_eq_hypergeometric :
    seriesG0 ℝ 3 3 =
      PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2)) := by
  set F : ℝ⟦X⟧ := seriesG0 ℝ 3 3
  set H : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2))
  have hH_disc : H.OnOpenDisc 1 := by
    refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := ordinaryHypergeometricCoefficient_third_le_one k
    dsimp only [H]
    rw [PowerSeries.coeff_mk, Real.norm_of_nonneg hb.1]
    exact hb.2
  let hSub : PowerSeries.OnOpenDisc.subring ℝ 1 :=
    ⟨H, PowerSeries.OnOpenDisc.mem_subring.mpr hH_disc⟩
  let xSub : PowerSeries.OnOpenDisc.subring ℝ 1 :=
    ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩
  let pSub : PowerSeries.OnOpenDisc.subring ℝ 1 :=
    4 * (xSub - 1) * hSub ^ 3 + 3 * hSub + 1
  have hcoe : (pSub : ℝ⟦X⟧) = 4 * (PowerSeries.X - 1) * H ^ 3 + 3 * H + 1 := by
    change (PowerSeries.OnOpenDisc.subring ℝ 1).subtype pSub = _
    dsimp only [pSub]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat]
    rfl
  have hP_H : (4 * (PowerSeries.X - 1) * H ^ 3 + 3 * H + 1).OnOpenDisc 1 := by
    rw [← hcoe]
    exact PowerSeries.OnOpenDisc.mem_subring.mp pSub.2
  have hHeval : ∀ x : ℝ, |x| < 1 →
      H.evalAt x = ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) x := by
    intro x hx
    have h1 := PowerSeries.OnOpenDisc.hasSum_evalAt hH_disc
      (by simpa [Real.norm_eq_abs] using hx : ‖x‖ < 1)
    have h2 := hasSum_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2)
      (by simpa [Real.norm_eq_abs] using hx : ‖x‖ < 1)
    have hcoeff : ∀ k : ℕ, PowerSeries.coeff k H =
        ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) k := by
      intro k; dsimp only [H]; rw [PowerSeries.coeff_mk]
    simp only [smul_eq_mul, hcoeff] at h1
    exact h1.unique h2
  have hP_H_zero : 4 * (PowerSeries.X - 1) * H ^ 3 + 3 * H + 1 = 0 := by
    refine powerSeries_eq_zero_of_evalAt_eq_zero one_pos hP_H fun x hx ↦ ?_
    have hx' : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
    let ev := PowerSeries.OnOpenDisc.evalAtHom ℝ hx'
    have hev : (4 * (PowerSeries.X - 1) * H ^ 3 + 3 * H + 1).evalAt x = ev pSub := by
      rw [← hcoe, PowerSeries.OnOpenDisc.evalAtHom_apply]
    rw [hev]
    dsimp only [pSub]
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, map_pow, map_one, map_ofNat,
      map_ofNat]
    simp only [ev, PowerSeries.OnOpenDisc.evalAtHom_apply, hSub, xSub, PowerSeries.evalAt_X]
    rw [hHeval x hx]
    exact real_ordinaryHypergeometric_one_third_two_thirds_half_cubic hx
  have hP_F_zero : 4 * (PowerSeries.X - 1) * F ^ 3 + 3 * F + 1 = 0 := by
    have had : altDenom (K := ℝ) 3 3 = 9 := by rw [altDenom_def]; norm_num
    have h49 : ((3 : ℝ) + 1) / altDenom (K := ℝ) 3 3 = 4 / 9 := by rw [had]; norm_num
    have h349 : ((3 : ℕ) : ℝ) * (4 / 9) = 4 / 3 := by norm_num
    have hres := implicitResidual_seriesG0_sub_one ℝ 3 3
    rw [h49, h349] at hres
    have h9 :
        (9 : ℝ⟦X⟧) * implicitResidual 3 (4 / 9 : ℝ) (4 / 3) (-(4 / 9)) (4 / 9) (F - 1) =
          4 * (PowerSeries.X - 1) * F ^ 3 + 3 * F + 1 := by
      rw [implicitResidual_apply, add_sub_cancel]
      simp only [PowerSeries.smul_eq_C_mul, map_neg, Nat.cast_ofNat]
      have h9c : PowerSeries.C (9 : ℝ) = (9 : ℝ⟦X⟧) := map_ofNat PowerSeries.C 9
      have hc4 : PowerSeries.C (9 : ℝ) * PowerSeries.C (4 / 9 : ℝ) = 4 := by
        rw [← map_mul, show (9 : ℝ) * (4 / 9 : ℝ) = 4 by norm_num, map_ofNat]
      have hc12 : PowerSeries.C (9 : ℝ) * PowerSeries.C (4 / 3 : ℝ) = 12 := by
        rw [← map_mul, show (9 : ℝ) * (4 / 3 : ℝ) = 12 by norm_num, map_ofNat]
      have hc_neg : PowerSeries.C (9 : ℝ) * -(PowerSeries.C (4 / 9 : ℝ)) = -4 := by
        rw [mul_neg, hc4]
      have hc3 : PowerSeries.C (3 : ℝ) = (3 : ℝ⟦X⟧) := map_ofNat PowerSeries.C 3
      have hterm3 : PowerSeries.C (9 : ℝ) *
            ((-PowerSeries.C (4 / 9 : ℝ) + PowerSeries.C (4 / 9 : ℝ) * PowerSeries.X) *
              (F ^ 3 - 1 - PowerSeries.C 3 * (F - 1))) =
          (-4 + 4 * PowerSeries.X) * (F ^ 3 - 1 - 3 * (F - 1)) := by
        rw [← mul_assoc, mul_add, hc_neg, ← mul_assoc, hc4, hc3]
      rw [← h9c, mul_sub, mul_add, mul_add, ← mul_assoc, hc4,
        ← mul_assoc (PowerSeries.C (9 : ℝ)), hc12, hterm3, h9c]
      ring
    rw [← h9, hres, mul_zero]
  have hdiff : (F - H) * (4 * (PowerSeries.X - 1) * (F ^ 2 + F * H + H ^ 2) + 3) = 0 := by
    calc
      (F - H) * (4 * (PowerSeries.X - 1) * (F ^ 2 + F * H + H ^ 2) + 3)
        = (4 * (PowerSeries.X - 1) * F ^ 3 + 3 * F + 1) -
            (4 * (PowerSeries.X - 1) * H ^ 3 + 3 * H + 1) := by ring
      _ = 0 - 0 := by rw [hP_F_zero, hP_H_zero]
      _ = 0 := sub_self 0
  have hunit : IsUnit (4 * (PowerSeries.X - 1) * (F ^ 2 + F * H + H ^ 2) + 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hF0 : PowerSeries.constantCoeff F = 1 := constantCoeff_seriesG0 ℝ 3 3
    have hH0 : PowerSeries.constantCoeff H = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      dsimp only [H]
      rw [PowerSeries.coeff_mk]
      simp [ordinaryHypergeometricCoefficient]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, hF0, hH0]
    norm_num
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hdiff)

/-- Full unit-disc convergence and real/complex `₂F₁(1/3, 2/3; 1/2; ξ)` evaluation for
`seriesG0 ℝ 3 3` (`CC26_4.tex:1332-1335`), plus agreement with `cubicR0Prime`. -/
theorem seriesG0_three_three_eq_ordinaryHypergeometric :
    (seriesG0 ℝ 3 3).OnOpenDisc 1 ∧
      (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 3 3)).OnOpenDisc 1 ∧
      (∀ ξ : ℝ, |ξ| < 1 →
        (seriesG0 ℝ 3 3).evalAt ξ = ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) ξ) ∧
      (∀ ξ : ℂ, ‖ξ‖ < 1 →
        (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 3 3)).evalAt ξ =
          ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) ξ) ∧
      (∀ {p q : ℝ}, p ≠ 0 → |chiHatParam 3 p q| < 1 →
        3 * q / p * (seriesG0 ℝ 3 3).evalAt (chiHatParam 3 p q) = cubicR0Prime p q) := by
  have hR : (seriesG0 ℝ 3 3).OnOpenDisc 1 := by
    rw [seriesG0_three_three_eq_hypergeometric]
    refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := ordinaryHypergeometricCoefficient_third_le_one k
    dsimp only
    rw [PowerSeries.coeff_mk, Real.norm_of_nonneg hb.1]
    exact hb.2
  have hC : (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 3 3)).OnOpenDisc 1 :=
    hR.map Complex.ofRealHom (C := 1) fun x ↦ by simp [Complex.norm_real]
  have hevR : ∀ ξ : ℝ, |ξ| < 1 →
      (seriesG0 ℝ 3 3).evalAt ξ = ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) ξ := by
    intro ξ hξ
    have h1 := PowerSeries.OnOpenDisc.hasSum_evalAt hR
      (by simpa [Real.norm_eq_abs] using hξ : ‖ξ‖ < 1)
    have h2 := hasSum_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2)
      (by simpa [Real.norm_eq_abs] using hξ : ‖ξ‖ < 1)
    have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (seriesG0 ℝ 3 3) =
        ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) k := by
      intro k; rw [seriesG0_three_three_eq_hypergeometric, PowerSeries.coeff_mk]
    simp only [smul_eq_mul, hcoeff] at h1
    exact h1.unique h2
  have hevC : ∀ ξ : ℂ, ‖ξ‖ < 1 →
      (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 3 3)).evalAt ξ =
        ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) ξ := by
    intro ξ hξ
    have h1 := PowerSeries.OnOpenDisc.hasSum_evalAt hC hξ
    have h2 := hasSum_ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (1 / 2) hξ
    have hcoeff : ∀ k : ℕ,
        PowerSeries.coeff k (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 3 3)) =
          ordinaryHypergeometricCoefficient (1 / 3 : ℂ) (2 / 3) (1 / 2) k := by
      intro k
      rw [PowerSeries.coeff_map, seriesG0_three_three_eq_hypergeometric, PowerSeries.coeff_mk]
      symm
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
        show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ordinaryHypergeometricCoefficient_ofReal]
      rfl
    simp only [smul_eq_mul, hcoeff] at h1
    exact h1.unique h2
  refine ⟨hR, hC, hevR, hevC, fun {p q} hp hξ ↦ ?_⟩
  rw [hevR _ hξ, cubicR0Prime_def, chiHatParam_odd_eq (by decide : Odd 3)]
  have h4 : ((3 - 1 : ℕ) : ℝ) ^ (3 - 1) * p ^ 3 = 4 * p ^ 3 := by norm_num
  rw [h4]

end CubicAltSeries

/-! ### Even-`n` obstruction (`CC26_4.tex:1368-1375`) and `n = 5, 7` scale factors -/

section EvenObstructionAndOddRoots

private lemma strict_bernoulli_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) {u : ℝ} (hu : u ≠ 1) :
    (n : ℝ) * u - ((n : ℝ) - 1) < u ^ n := by
  rcases le_or_gt u 0 with hu0 | hu_pos
  · have hpow : 0 ≤ u ^ n := hn.pow_nonneg u
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  · have hpos : ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, -1 < x → x ≠ 0 → 1 + (m : ℝ) * x < (1 + x) ^ m := by
      intro m hm x hx hx0
      induction m with
      | zero => omega
      | succ m ih =>
        rcases le_or_gt m 1 with hm1 | hm2
        · obtain rfl : m = 1 := by omega
          norm_num
          nlinarith [sq_pos_of_ne_zero hx0]
        · have ihm := ih hm2
          have h1x : 0 < 1 + x := by linarith
          have hmul : (1 + (m : ℝ) * x) * (1 + x) < (1 + x) ^ m * (1 + x) :=
            mul_lt_mul_of_pos_right ihm h1x
          have hsq : 0 < (m : ℝ) * x ^ 2 :=
            mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero hx0)
          rw [pow_succ]
          push_cast
          nlinarith
    have hx := hpos n hn2 (u - 1) (by linarith) (sub_ne_zero.mpr hu)
    rw [show 1 + (u - 1) = u by ring] at hx
    linarith

/-- Even-`n` obstruction (`CC26_4.tex:1368-1375`): for every even `n ≥ 2`, `s₀ = -n / (n - 1)`
solves the constraint equation `s^n / (s + 1) = -n^n / (n - 1)^(n - 1)` AND forces
`altDenom n s₀ = 0`, and over `ℝ` it is the unique real solution to `altScalePolySigned n s = 0`. -/
theorem even_altScalePoly_obstruction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (heven : Even n) (hn : 2 ≤ n) :
    let s0 : K := -(n : K) / ((n - 1 : ℕ) : K)
    altScalePolySigned n s0 = 0 ∧ altDenom n s0 = 0 ∧
      s0 ^ n / (s0 + 1) = -((n : K) ^ n / ((n - 1 : ℕ) : K) ^ (n - 1)) := by
  intro s0
  have hn1_nz : ((n - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hden : altDenom n s0 = 0 := by
    rw [altDenom_def]
    dsimp only [s0]
    field_simp [hn1_nz]
    rw [← hcast]
    ring
  have hs0_pow : s0 ^ n = (n : K) ^ n / ((n - 1 : ℕ) : K) ^ n := by
    dsimp only [s0]
    rw [div_pow, heven.neg_pow]
  have hs0_p1 : s0 + 1 = -(1 : K) / ((n - 1 : ℕ) : K) := by
    dsimp only [s0]
    field_simp [hn1_nz]
    rw [← hcast]
    ring
  have hpow_split : ((n - 1 : ℕ) : K) ^ n = ((n - 1 : ℕ) : K) ^ (n - 1) * ((n - 1 : ℕ) : K) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.add_sub_cancel, pow_succ]
  have hpoly : altScalePolySigned n s0 = 0 := by
    rw [altScalePolySigned_even heven, hs0_pow, hs0_p1, hpow_split]
    field_simp [hn1_nz]
    rw [← hcast]
    ring
  have hdiv : s0 ^ n / (s0 + 1) = -((n : K) ^ n / ((n - 1 : ℕ) : K) ^ (n - 1)) := by
    rw [hs0_pow, hs0_p1, hpow_split]
    field_simp [hn1_nz]
  exact ⟨hpoly, hden, hdiv⟩

/-- Over `ℝ`, for even `n ≥ 2`, `s₀ = -n / (n - 1)` is the unique real root of
`altScalePolySigned n s = 0` (`CC26_4.tex:1373`). -/
theorem even_altScalePoly_unique_real {n : ℕ} (heven : Even n) (hn : 2 ≤ n) {s : ℝ}
    (hs : altScalePolySigned n s = 0) :
    s = -(n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  by_contra hne
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  set s0 : ℝ := -(n : ℝ) / ((n - 1 : ℕ) : ℝ)
  set u : ℝ := s / s0
  have hs0_neg : s0 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hn_pos) hn1_pos
  have hu_ne : u ≠ 1 := fun h1 ↦ hne (by simpa [u, s0, div_eq_one_iff_eq hs0_neg.ne] using h1)
  have hbern := strict_bernoulli_even heven hn hu_ne
  have hs_eq : s = s0 * u := by dsimp [u]; field_simp [hs0_neg.ne]
  have hpow_split : ((n - 1 : ℕ) : ℝ) ^ n = ((n - 1 : ℕ) : ℝ) ^ (n - 1) * ((n - 1 : ℕ) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.add_sub_cancel, pow_succ]
  have hs0_pow : s0 ^ n = (n : ℝ) ^ n / ((n - 1 : ℕ) : ℝ) ^ n := by
    dsimp [s0]; rw [div_pow, heven.neg_pow]
  have hval : altScalePolySigned n s =
      ((n : ℝ) ^ n / ((n - 1 : ℕ) : ℝ)) * (u ^ n - (n : ℝ) * u + ((n : ℝ) - 1)) := by
    rw [altScalePolySigned_even heven, hs_eq, mul_pow, hs0_pow, hpow_split]
    field_simp [hn1_pos.ne']
    dsimp [s0]
    field_simp [hn1_pos.ne']
    rw [← hcast]
    ring
  rw [hs] at hval
  have hpos_fac : 0 < (n : ℝ) ^ n / ((n - 1 : ℕ) : ℝ) := by positivity
  have hpos_br : 0 < u ^ n - (n : ℝ) * u + ((n : ℝ) - 1) := by linarith
  nlinarith

/-- On `(0, ∞)`, `altScalePoly n` has at most one root for every `n ≥ 2`. -/
theorem altScalePoly_pos_unique {n : ℕ} (hn : 2 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hfs : altScalePoly n s = 0) (hft : altScalePoly n t = 0) : s = t := by
  have hn1 : ((n - 1 : ℕ) : ℝ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hq : s ^ n / (s + 1) = t ^ n / (t + 1) := by
    have hs' := (altScalePoly_eq_zero_iff hn1 (by linarith)).mp hfs
    have ht' := (altScalePoly_eq_zero_iff hn1 (by linarith)).mp hft
    exact hs'.trans ht'.symm
  have hcross : s ^ n * (t + 1) = t ^ n * (s + 1) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp hq
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hpow_lt : s ^ n < t ^ n := pow_lt_pow_left₀ hlt hs.le (by omega)
    have hpow_pred : s ^ (n - 1) < t ^ (n - 1) := pow_lt_pow_left₀ hlt hs.le (by omega)
    have hmul : s ^ n * t < t ^ n * s := by
      have : s ^ n = s * s ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [Nat.add_sub_cancel, pow_succ']
      have : t ^ n = t * t ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [Nat.add_sub_cancel, pow_succ']
      nlinarith [mul_pos hs ht]
    linarith
  · rfl
  · have hpow_lt : t ^ n < s ^ n := pow_lt_pow_left₀ hgt ht.le (by omega)
    have hpow_pred : t ^ (n - 1) < s ^ (n - 1) := pow_lt_pow_left₀ hgt ht.le (by omega)
    have hmul : t ^ n * s < s ^ n * t := by
      have : s ^ n = s * s ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [Nat.add_sub_cancel, pow_succ']
      have : t ^ n = t * t ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [Nat.add_sub_cancel, pow_succ']
      nlinarith [mul_pos hs ht]
    linarith

/-- Factorization `altScalePoly 5 s = (4s + 5)^2 * (16s^3 - 40s^2 + 75s - 125)`. -/
theorem altScalePoly_five_factor {K : Type*} [CommRing K] (s : K) :
    altScalePoly 5 s = (4 * s + 5) ^ 2 * (16 * s ^ 3 - 40 * s ^ 2 + 75 * s - 125) := by
  rw [altScalePoly_def]
  norm_num
  ring

/-- Existence and uniqueness on `(0, ∞)` of `s₅`, together with its minimal cubic polynomial
and 9-decimal enclosure `s₅ ∈ (2.063286489, 2.063286490)` (`CC26_4.tex:1251,1347`). -/
theorem exists_unique_s5 :
    ∃! s : ℝ, 0 < s ∧ altScalePoly 5 s = 0 := by
  let a : ℝ := 2063286489 / 10 ^ 9
  let b : ℝ := 2063286490 / 10 ^ 9
  let f : ℝ → ℝ := fun s ↦ altScalePoly 5 s
  have hcont : ContinuousOn f (Set.Icc a b) := by
    refine Continuous.continuousOn ?_
    unfold f altScalePoly
    fun_prop
  have ha_neg : f a < 0 := by dsimp [f, a, altScalePoly]; norm_num
  have hb_pos : 0 < f b := by dsimp [f, b, altScalePoly]; norm_num
  obtain ⟨s, hsIcc, hfs⟩ :=
    intermediate_value_Icc (by dsimp [a, b]; norm_num : a ≤ b) hcont ⟨ha_neg.le, hb_pos.le⟩
  have hsa : a < s := lt_of_le_of_ne hsIcc.1 fun h ↦ by linarith [h ▸ ha_neg]
  have hs_pos : 0 < s := lt_trans (by dsimp [a]; positivity) hsa
  refine ⟨s, ⟨hs_pos, hfs⟩, ?_⟩
  rintro t ⟨ht_pos, hft⟩
  exact altScalePoly_pos_unique (by norm_num) ht_pos hs_pos hft hfs

/-- Minimal cubic and 9-decimal enclosure for any positive root `s₅` of `altScalePoly 5`. -/
theorem s5_cubic_and_bounds {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 5 s = 0) :
    (16 * s ^ 3 - 40 * s ^ 2 + 75 * s - 125 = 0) ∧
      2063286489 / 10 ^ 9 < s ∧ s < 2063286490 / 10 ^ 9 := by
  have h4s5 : (4 * s + 5) ^ 2 ≠ 0 := by nlinarith
  have hminp : 16 * s ^ 3 - 40 * s ^ 2 + 75 * s - 125 = 0 := by
    have hfac := altScalePoly_five_factor s
    rw [hs] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left h4s5
  let a : ℝ := 2063286489 / 10 ^ 9
  let b : ℝ := 2063286490 / 10 ^ 9
  have hcont : ContinuousOn (fun x : ℝ ↦ altScalePoly 5 x) (Set.Icc a b) := by
    refine Continuous.continuousOn ?_
    unfold altScalePoly
    fun_prop
  have ha_neg : altScalePoly 5 a < 0 := by dsimp [a, altScalePoly]; norm_num
  have hb_pos : 0 < altScalePoly 5 b := by dsimp [b, altScalePoly]; norm_num
  obtain ⟨s0, hsIcc, hfs0⟩ :=
    intermediate_value_Icc (by dsimp [a, b]; norm_num : a ≤ b) hcont ⟨ha_neg.le, hb_pos.le⟩
  have hsa : a < s0 := lt_of_le_of_ne hsIcc.1 fun h ↦ by linarith [h ▸ ha_neg]
  have hsb : s0 < b := lt_of_le_of_ne hsIcc.2 fun h ↦ by linarith [h ▸ hb_pos]
  have hs0_pos : 0 < s0 := lt_trans (by dsimp [a]; positivity) hsa
  have heq : s = s0 := altScalePoly_pos_unique (by norm_num) hs_pos hs0_pos hs hfs0
  exact ⟨hminp, heq ▸ hsa, heq ▸ hsb⟩

/-- Existence and uniqueness on `(0, ∞)` of `s₇` (`CC26_4.tex:1357`). -/
theorem exists_unique_s7 :
    ∃! s : ℝ, 0 < s ∧ altScalePoly 7 s = 0 := by
  let a : ℝ := 1740430986 / 10 ^ 9
  let b : ℝ := 1740430987 / 10 ^ 9
  let f : ℝ → ℝ := fun s ↦ altScalePoly 7 s
  have hcont : ContinuousOn f (Set.Icc a b) := by
    refine Continuous.continuousOn ?_
    unfold f altScalePoly
    fun_prop
  have ha_neg : f a < 0 := by dsimp [f, a, altScalePoly]; norm_num
  have hb_pos : 0 < f b := by dsimp [f, b, altScalePoly]; norm_num
  obtain ⟨s, hsIcc, hfs⟩ :=
    intermediate_value_Icc (by dsimp [a, b]; norm_num : a ≤ b) hcont ⟨ha_neg.le, hb_pos.le⟩
  have hsa : a < s := lt_of_le_of_ne hsIcc.1 fun h ↦ by linarith [h ▸ ha_neg]
  have hs_pos : 0 < s := lt_trans (by dsimp [a]; positivity) hsa
  refine ⟨s, ⟨hs_pos, hfs⟩, ?_⟩
  rintro t ⟨ht_pos, hft⟩
  exact altScalePoly_pos_unique (by norm_num) ht_pos hs_pos hft hfs

/-- 9-decimal enclosure `s₇ ∈ (1.740430986, 1.740430987)` (`CC26_4.tex:1357`). -/
theorem s7_bounds {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 7 s = 0) :
    1740430986 / 10 ^ 9 < s ∧ s < 1740430987 / 10 ^ 9 := by
  let a : ℝ := 1740430986 / 10 ^ 9
  let b : ℝ := 1740430987 / 10 ^ 9
  have hcont : ContinuousOn (fun x : ℝ ↦ altScalePoly 7 x) (Set.Icc a b) := by
    refine Continuous.continuousOn ?_
    unfold altScalePoly
    fun_prop
  have ha_neg : altScalePoly 7 a < 0 := by dsimp [a, altScalePoly]; norm_num
  have hb_pos : 0 < altScalePoly 7 b := by dsimp [b, altScalePoly]; norm_num
  obtain ⟨s0, hsIcc, hfs0⟩ :=
    intermediate_value_Icc (by dsimp [a, b]; norm_num : a ≤ b) hcont ⟨ha_neg.le, hb_pos.le⟩
  have hsa : a < s0 := lt_of_le_of_ne hsIcc.1 fun h ↦ by linarith [h ▸ ha_neg]
  have hsb : s0 < b := lt_of_le_of_ne hsIcc.2 fun h ↦ by linarith [h ▸ hb_pos]
  have hs0_pos : 0 < s0 := lt_trans (by dsimp [a]; positivity) hsa
  have heq : s = s0 := altScalePoly_pos_unique (by norm_num) hs_pos hs0_pos hs hfs0
  exact ⟨heq ▸ hsa, heq ▸ hsb⟩

end EvenObstructionAndOddRoots

end Papers.arxiv_2606_23750
