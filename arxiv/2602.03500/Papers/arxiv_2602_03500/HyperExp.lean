module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.Basic
public import PaperLib.Analysis.Nevanlinna.LogarithmicBorel

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Order, Hyper-Order, and the $n$-th Tropical Hyper-Exponential Function

Formalizes the order `tropOrder`, hyper-order `tropHyperOrder` (reusing the canonical
`MeasureTheory.logHyperOrder`), the classical tropical hyper-exponential function `tropHyperExp`
`e_α`, its $n$-th tropical generalization `tropHyperExpN` `e_{n, α}`, and all structural,
entireness, exact-degree, and hyper-order properties from Section 3 of
*n-th Tropical Nevanlinna Theory* (`arXiv:2602.03500`).

## Main declarations

* `Papers.arxiv_2602_03500.tropOrder`, `Papers.arxiv_2602_03500.tropHyperOrder`:
  order and hyper-order of an $n$-th tropical meromorphic function.
* `Papers.arxiv_2602_03500.tropHyperExp`, `Papers.arxiv_2602_03500.tropHyperExp_eq_series`,
  `Papers.arxiv_2602_03500.tropHyperExp_shift_one`: classical tropical hyper-exponential
  function `e_α`, its infinite geometric series representation, and the shift identity
  `e_α (x + 1) = α * e_α x`.
* `Papers.arxiv_2602_03500.tropHyperExpN`, `Papers.arxiv_2602_03500.tropHyperExpN_one_eq`,
  `Papers.arxiv_2602_03500.tropHyperExpN_rightPoly`,
  `Papers.arxiv_2602_03500.tropHyperExpN_leftPoly`,
  `Papers.arxiv_2602_03500.tropHyperExpN_tropJump_int`,
  `Papers.arxiv_2602_03500.tropHyperExpN_tropJump_nonint`: the $n$-th tropical
  hyper-exponential function `e_{n, α}`, local polynomial formulas, and exact multiplicity jumps.
* `Papers.arxiv_2602_03500.tropHyperExpN_nonneg`,
  `Papers.arxiv_2602_03500.tropHyperExpN_monotone`,
  `Papers.arxiv_2602_03500.tropHyperExpN_isTropicalEntire`,
  `Papers.arxiv_2602_03500.tropHyperExpN_exactDeg`,
  `Papers.arxiv_2602_03500.tropHyperExpN_hyperOrder`: non-negativity, monotonicity, $n$-th
  tropical entireness, exact degree `n`, and unit hyper-order `ρ₂(e_{n, α}) = 1`.

## Source correspondence

* Section 3 (order/hyper-order definitions, Definitions 3.6 & 3.7, Proposition )
  of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial ENNReal Topology

namespace Papers.arxiv_2602_03500

/-! ### 1. Order and Hyper-Order -/

/-- Order `\rho(f) = \limsup_{r \to \infty} \log^+ T(r, f) / \log r` of an `n`-th tropical
meromorphic function. -/
def tropOrder (n : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (tropChar n f r) / Real.log r))
    Filter.atTop

theorem tropOrder_def (n : ℕ) (f : ℝ → ℝ) :
    tropOrder n f =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (tropChar n f r) / Real.log r))
        Filter.atTop := rfl

/-- Hyper-order `\rho_2(f) = \limsup_{r \to \infty} \log^+ \log^+ T(r, f) / \log r`, directly
defined as `MeasureTheory.logHyperOrder (tropChar n f)`. -/
def tropHyperOrder (n : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  MeasureTheory.logHyperOrder (tropChar n f)

theorem tropHyperOrder_def (n : ℕ) (f : ℝ → ℝ) :
    tropHyperOrder n f = MeasureTheory.logHyperOrder (tropChar n f) := rfl

theorem tropHyperOrder_le_of_le {n : ℕ} {f : ℝ → ℝ} {T : ℝ → ℝ} (C D : ℝ)
    (h : ∀ᶠ r in Filter.atTop, 0 ≤ tropChar n f r ∧ tropChar n f r ≤ C * T r + D) :
    tropHyperOrder n f ≤ MeasureTheory.logHyperOrder T :=
  MeasureTheory.logHyperOrder_le_of_eventually_le C D h

theorem tropHyperOrder_le_of_eventually_le {n m : ℕ} {f g : ℝ → ℝ} (C D : ℝ)
    (h : ∀ᶠ r in Filter.atTop, 0 ≤ tropChar n f r ∧ tropChar n f r ≤ C * tropChar m g r + D) :
    tropHyperOrder n f ≤ tropHyperOrder m g :=
  MeasureTheory.logHyperOrder_le_of_eventually_le C D h

/-! ### 2. Classical Tropical Hyper-Exponential Function `e_α` -/

/-- Classical tropical hyper-exponential function
`e_α(x) = α ^ ⌊x⌋ * (x - ⌊x⌋ + 1 / (α - 1))` for `|α| > 1`. -/
def tropHyperExp (α x : ℝ) : ℝ :=
  α ^ (⌊x⌋ : ℤ) * (x - (⌊x⌋ : ℝ) + 1 / (α - 1))

theorem tropHyperExp_def (α x : ℝ) :
    tropHyperExp α x = α ^ (⌊x⌋ : ℤ) * (x - (⌊x⌋ : ℝ) + 1 / (α - 1)) := rfl

/-- Geometric tail series identity `∑' k : ℕ, α ^ (m - 1 - k) = α ^ m / (α - 1)` for `|α| > 1`. -/
theorem tsum_zpow_sub_one_sub {α : ℝ} (hα : 1 < |α|) (m : ℤ) :
    (∑' k : ℕ, α ^ (m - 1 - (k : ℤ))) = α ^ m / (α - 1) := by
  have hα0 : α ≠ 0 := by intro h; rw [h, abs_zero] at hα; linarith
  have hα1 : α - 1 ≠ 0 := by
    intro h; have h1 : α = 1 := by linarith
    rw [h1, abs_one] at hα; exact lt_irrefl 1 hα
  have hnorm : ‖α⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_eq_abs]; exact inv_lt_one_of_one_lt₀ hα
  have hterm : ∀ k : ℕ, α ^ (m - 1 - (k : ℤ)) = α ^ (m - 1) * (α⁻¹) ^ k := fun k ↦ by
    rw [zpow_sub₀ hα0, zpow_natCast, inv_pow, div_eq_mul_inv]
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
  rw [zpow_sub_one₀ hα0]; field_simp [hα0, hα1]

/-- Series representation of `tropHyperExp α x` for `|α| > 1`. -/
theorem tropHyperExp_eq_series {α : ℝ} (hα : 1 < |α|) (x : ℝ) :
    tropHyperExp α x = α ^ (⌊x⌋ : ℤ) * (x - (⌊x⌋ : ℝ)) +
      ∑' k : ℕ, α ^ ((⌊x⌋ : ℤ) - 1 - (k : ℤ)) := by
  rw [tropHyperExp_def, tsum_zpow_sub_one_sub hα ⌊x⌋]; ring

/-- Shift equation `e_α(x + 1) = α * e_α(x)` for `|α| > 1`. -/
theorem tropHyperExp_shift_one {α : ℝ} (hα : 1 < |α|) (x : ℝ) :
    tropHyperExp α (x + 1) = α * tropHyperExp α x := by
  have hα0 : α ≠ 0 := by intro h; rw [h, abs_zero] at hα; linarith
  rw [tropHyperExp_def, tropHyperExp_def, Int.floor_add_one, Int.cast_add, Int.cast_one,
    zpow_add_one₀ hα0]
  ring

/-! ### 3. The $n$-th Tropical Hyper-Exponential Function `e_{n, α}` -/

/-- Summand of the infinite tail series in `e_{n, α}` at integer index `i`. -/
def tropHyperExpNTerm (n : ℕ) (α : ℝ) (i : ℤ) : ℝ :=
  sgnRight (i : ℝ) ^ (n + 1) * α ^ i * (((i + 1 : ℤ) : ℝ) ^ n - (i : ℝ) ^ n)

theorem tropHyperExpNTerm_def (n : ℕ) (α : ℝ) (i : ℤ) :
    tropHyperExpNTerm n α i =
      sgnRight (i : ℝ) ^ (n + 1) * α ^ i * (((i + 1 : ℤ) : ℝ) ^ n - (i : ℝ) ^ n) := rfl

/-- Backward tail sum `∑_{i = -∞}^{m - 1} sgn(i^+)^{n+1} α^i ((i+1)^n - i^n)` for `e_{n, α}`. -/
def tropHyperExpNTail (n : ℕ) (α : ℝ) (m : ℤ) : ℝ :=
  ∑' k : ℕ, tropHyperExpNTerm n α (m - 1 - (k : ℤ))

theorem tropHyperExpNTail_def (n : ℕ) (α : ℝ) (m : ℤ) :
    tropHyperExpNTail n α m = ∑' k : ℕ, tropHyperExpNTerm n α (m - 1 - (k : ℤ)) := rfl

private lemma tropHyperExpNTerm_nonneg {n : ℕ} {α : ℝ} (hα : 1 < α) (i : ℤ) :
    0 ≤ tropHyperExpNTerm n α i := by
  have hpow : 0 ≤ α ^ i := zpow_nonneg (by linarith) i
  rcases le_or_gt (0 : ℤ) i with hi | hi
  · have hiR : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    rw [tropHyperExpNTerm_def, sgnRight_nonneg hiR, one_pow, one_mul, Int.cast_add, Int.cast_one]
    exact mul_nonneg hpow (sub_nonneg.mpr (pow_le_pow_left₀ hiR (by linarith) n))
  · have hiR : (i : ℝ) < 0 := Int.cast_lt_zero.mpr hi
    have hneg_le : (0 : ℝ) ≤ -((i + 1 : ℤ) : ℝ) := by
      have : ((i + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
      linarith
    have hpow_le : (-((i + 1 : ℤ) : ℝ)) ^ n ≤ (-(i : ℝ)) ^ n :=
      pow_le_pow_left₀ hneg_le (by rw [Int.cast_add, Int.cast_one]; linarith) n
    have hrew : (-1 : ℝ) ^ (n + 1) * (((i + 1 : ℤ) : ℝ) ^ n - (i : ℝ) ^ n) =
        (-(i : ℝ)) ^ n - (-((i + 1 : ℤ) : ℝ)) ^ n := by
      rw [neg_eq_neg_one_mul (i : ℝ), neg_eq_neg_one_mul ((i + 1 : ℤ) : ℝ), mul_pow, mul_pow,
        pow_succ]
      ring
    rw [tropHyperExpNTerm_def, sgnRight_neg hiR, mul_right_comm, hrew]
    exact mul_nonneg (sub_nonneg.mpr hpow_le) hpow

/-- Summability of the backward tail series defining `e_{n, α}` for `α > 1`. -/
theorem summable_tropHyperExpN_tail (n : ℕ) {α : ℝ} (hα : 1 < α) (m : ℤ) :
    Summable (fun k : ℕ ↦ tropHyperExpNTerm n α (m - 1 - (k : ℤ))) := by
  have hαp : 0 < α := by linarith
  have hnorm : ‖α⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hαp]; exact inv_lt_one_of_one_lt₀ hα
  let M : ℝ := |(m : ℝ)| + 2
  let bound : ℕ → ℝ := fun k ↦
    2 * α ^ (m - 1) * ((2 * M) ^ n * (α⁻¹) ^ k + (2 : ℝ) ^ n * ((k : ℝ) ^ n * (α⁻¹) ^ k))
  have hsum_bound : Summable bound :=
    (((summable_geometric_of_norm_lt_one hnorm).mul_left _).add
      ((summable_pow_mul_geometric_of_norm_lt_one n hnorm).mul_left _)).mul_left _
  refine Summable.of_norm_bounded hsum_bound fun k ↦ ?_
  have hs_abs : |sgnRight ((m - 1 - (k : ℤ) : ℤ) : ℝ) ^ (n + 1)| = 1 := by
    rw [abs_pow, sgnRight_def]; split_ifs <;> norm_num
  have hα_zpow : |α ^ (m - 1 - (k : ℤ))| = α ^ (m - 1) * (α⁻¹) ^ k := by
    rw [zpow_sub₀ hαp.ne', zpow_natCast, inv_pow, div_eq_mul_inv, abs_of_nonneg (by positivity)]
  have hk_abs : |-(k : ℝ)| = (k : ℝ) := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
  have h1 : |(((m - 1 - (k : ℤ) + 1 : ℤ) : ℝ))| ≤ M + (k : ℝ) := by
    push_cast
    have h := abs_add_le (m : ℝ) (-(k : ℝ))
    rw [hk_abs] at h
    rw [show (m : ℝ) - 1 - (k : ℝ) + 1 = (m : ℝ) + -(k : ℝ) by ring]
    dsimp only [M]; linarith
  have h2 : |((m - 1 - (k : ℤ) : ℤ) : ℝ)| ≤ M + (k : ℝ) := by
    push_cast
    rw [show (m : ℝ) - 1 - (k : ℝ) = (m : ℝ) + (-1 - (k : ℝ)) by ring]
    have hab1 := abs_add_le (m : ℝ) (-1 - (k : ℝ))
    have hab2 : |-1 - (k : ℝ)| = 1 + (k : ℝ) := by
      rw [show (-1 : ℝ) - (k : ℝ) = -(1 + (k : ℝ)) by ring, abs_neg, abs_of_nonneg (by positivity)]
    dsimp only [M]; linarith
  have hpow_le : (M + (k : ℝ)) ^ n ≤ (2 * M) ^ n + (2 : ℝ) ^ n * (k : ℝ) ^ n := by
    rcases le_total M (k : ℝ) with hMk | hkM
    · calc (M + (k : ℝ)) ^ n ≤ (2 * (k : ℝ)) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = (2 : ℝ) ^ n * (k : ℝ) ^ n := mul_pow 2 (k : ℝ) n
        _ ≤ (2 * M) ^ n + (2 : ℝ) ^ n * (k : ℝ) ^ n := le_add_of_nonneg_left (by positivity)
    · calc (M + (k : ℝ)) ^ n ≤ (2 * M) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith) n
        _ ≤ (2 * M) ^ n + (2 : ℝ) ^ n * (k : ℝ) ^ n := le_add_of_nonneg_right (by positivity)
  have hdiff_le : |(((m - 1 - (k : ℤ) + 1 : ℤ) : ℝ)) ^ n - ((m - 1 - (k : ℤ) : ℤ) : ℝ) ^ n| ≤
      2 * ((2 * M) ^ n + (2 : ℝ) ^ n * (k : ℝ) ^ n) := by
    calc |(((m - 1 - (k : ℤ) + 1 : ℤ) : ℝ)) ^ n - ((m - 1 - (k : ℤ) : ℤ) : ℝ) ^ n|
        ≤ |(((m - 1 - (k : ℤ) + 1 : ℤ) : ℝ)) ^ n| + |((m - 1 - (k : ℤ) : ℤ) : ℝ) ^ n| :=
          abs_sub _ _
      _ = |(((m - 1 - (k : ℤ) + 1 : ℤ) : ℝ))| ^ n + |((m - 1 - (k : ℤ) : ℤ) : ℝ)| ^ n := by
          rw [abs_pow, abs_pow]
      _ ≤ (M + (k : ℝ)) ^ n + (M + (k : ℝ)) ^ n :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 n) (pow_le_pow_left₀ (abs_nonneg _) h2 n)
      _ ≤ 2 * ((2 * M) ^ n + (2 : ℝ) ^ n * (k : ℝ) ^ n) := by linarith
  rw [tropHyperExpNTerm_def, Real.norm_eq_abs, abs_mul, abs_mul, hs_abs, one_mul, hα_zpow]
  have hmul := mul_le_mul_of_nonneg_left hdiff_le
    (by positivity : 0 ≤ α ^ (m - 1) * (α⁻¹) ^ k)
  dsimp only [bound]; linarith

/-- The $n$-th tropical hyper-exponential function `e_{n, α}(x)` for `α > 1` and `n ≥ 1`. -/
def tropHyperExpN (n : ℕ) (α x : ℝ) : ℝ :=
  sgnRight x ^ (n + 1) * α ^ (⌊x⌋ : ℤ) * (x ^ n - (⌊x⌋ : ℝ) ^ n) + tropHyperExpNTail n α ⌊x⌋

theorem tropHyperExpN_def (n : ℕ) (α x : ℝ) :
    tropHyperExpN n α x =
      sgnRight x ^ (n + 1) * α ^ (⌊x⌋ : ℤ) * (x ^ n - (⌊x⌋ : ℝ) ^ n) +
        tropHyperExpNTail n α ⌊x⌋ := rfl

/-- When `n = 1` and `α > 1`, `e_{1, α}` coincides with `e_α`. -/
theorem tropHyperExpN_one_eq {α : ℝ} (hα : 1 < α) (x : ℝ) :
    tropHyperExpN 1 α x = tropHyperExp α x := by
  have hαabs : 1 < |α| := by rwa [abs_of_pos (by linarith)]
  rw [tropHyperExpN_def, tropHyperExpNTail_def, tropHyperExp_eq_series hαabs]
  simp only [tropHyperExpNTerm_def, show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, one_mul, pow_one,
    Int.cast_add, Int.cast_one, add_sub_cancel_left, mul_one]

private lemma tropHyperExpNTail_succ (n : ℕ) {α : ℝ} (hα : 1 < α) (m : ℤ) :
    tropHyperExpNTail n α (m + 1) = tropHyperExpNTerm n α m + tropHyperExpNTail n α m := by
  rw [tropHyperExpNTail_def, (summable_tropHyperExpN_tail n hα (m + 1)).tsum_eq_zero_add]
  congr 1
  · simp
  · rw [tropHyperExpNTail_def]; refine tsum_congr fun k ↦ ?_; congr 1; omega

private lemma tropHyperExpNTail_nonneg (n : ℕ) {α : ℝ} (hα : 1 < α) (m : ℤ) :
    0 ≤ tropHyperExpNTail n α m :=
  tsum_nonneg fun _ ↦ tropHyperExpNTerm_nonneg hα _

private def hyperExpPiecePoly (n : ℕ) (α : ℝ) (m : ℤ) : ℝ[X] :=
  Polynomial.C (sgnRight (m : ℝ) ^ (n + 1) * α ^ m) * Polynomial.X ^ n +
    Polynomial.C (tropHyperExpNTail n α m - sgnRight (m : ℝ) ^ (n + 1) * α ^ m * (m : ℝ) ^ n)

private lemma hyperExpPiecePoly_natDegree_le (n : ℕ) (α : ℝ) (m : ℤ) :
    (hyperExpPiecePoly n α m).natDegree ≤ n :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    (by rw [Polynomial.natDegree_C]; exact Nat.zero_le n))

private lemma tropHyperExpN_eq_piecePoly (n : ℕ) {α : ℝ} (hα : 1 < α) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    tropHyperExpN n α x = (hyperExpPiecePoly n α m).eval x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hfl : ⌊(m : ℝ) + 1⌋ = m + 1 := by
      rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [tropHyperExpN_def, hfl, Int.cast_add, Int.cast_one, sub_self, mul_zero, zero_add,
      tropHyperExpNTail_succ n hα m]
    simp only [hyperExpPiecePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, tropHyperExpNTerm_def, Int.cast_add, Int.cast_one]
    ring
  · have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hx.1, hlt⟩
    have hsgn : sgnRight x = sgnRight (m : ℝ) := by
      rcases le_or_gt (0 : ℤ) m with hm | hm
      · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [sgnRight_nonneg (hmR.trans hx.1), sgnRight_nonneg hmR]
      · have hm1 : ((m + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
        rw [Int.cast_add, Int.cast_one] at hm1
        rw [sgnRight_neg (lt_of_lt_of_le hlt hm1), sgnRight_neg (Int.cast_lt_zero.mpr hm)]
    rw [tropHyperExpN_def, hfl, hsgn]
    simp only [hyperExpPiecePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- Explicit local right polynomial of `e_{n, α}` at any real point `x`. -/
theorem tropHyperExpN_rightPoly (n : ℕ) {α : ℝ} (hα : 1 < α) (x : ℝ) :
    rightPoly (tropHyperExpN n α) x =
      Polynomial.C (sgnRight x ^ (n + 1) * α ^ (⌊x⌋ : ℤ)) * Polynomial.X ^ n +
        Polynomial.C (tropHyperExpNTail n α ⌊x⌋ -
          sgnRight x ^ (n + 1) * α ^ (⌊x⌋ : ℤ) * (⌊x⌋ : ℝ) ^ n) := by
  let m : ℤ := ⌊x⌋
  have hxm : (m : ℝ) ≤ x := Int.floor_le x
  have hxm1 : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hsgn : sgnRight x = sgnRight (m : ℝ) := by
    rcases le_or_gt (0 : ℤ) m with hm | hm
    · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [sgnRight_nonneg (hmR.trans hxm), sgnRight_nonneg hmR]
    · have hm1 : ((m + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
      rw [Int.cast_add, Int.cast_one] at hm1
      rw [sgnRight_neg (lt_of_lt_of_le hxm1 hm1), sgnRight_neg (Int.cast_lt_zero.mpr hm)]
  rw [hsgn]
  exact rightPoly_eq_of_eqOn (sub_pos.mpr hxm1) fun t ht ↦
    tropHyperExpN_eq_piecePoly n hα m ⟨hxm.trans ht.1, by linarith [ht.2]⟩

/-- Explicit local left polynomial of `e_{n, α}` at any real point `x`. -/
theorem tropHyperExpN_leftPoly (n : ℕ) {α : ℝ} (hα : 1 < α) (x : ℝ) :
    leftPoly (tropHyperExpN n α) x =
      Polynomial.C (sgnLeft x ^ (n + 1) * α ^ (⌈x⌉ - 1 : ℤ)) * Polynomial.X ^ n +
        Polynomial.C (tropHyperExpNTail n α (⌈x⌉ - 1) -
          sgnLeft x ^ (n + 1) * α ^ (⌈x⌉ - 1 : ℤ) * ((⌈x⌉ - 1 : ℤ) : ℝ) ^ n) := by
  let m : ℤ := ⌈x⌉ - 1
  have hxm1 : x ≤ (m : ℝ) + 1 := by dsimp only [m]; push_cast; linarith [Int.le_ceil x]
  have hmx : (m : ℝ) < x := by dsimp only [m]; push_cast; linarith [Int.ceil_lt_add_one x]
  have hsgn : sgnLeft x = sgnRight (m : ℝ) := by
    rcases le_or_gt (0 : ℤ) m with hm | hm
    · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [sgnLeft_pos (lt_of_le_of_lt hmR hmx), sgnRight_nonneg hmR]
    · have hm1 : ((m + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
      rw [Int.cast_add, Int.cast_one] at hm1
      rw [sgnLeft_nonpos (hxm1.trans hm1), sgnRight_neg (Int.cast_lt_zero.mpr hm)]
  rw [hsgn]
  exact leftPoly_eq_of_eqOn (sub_pos.mpr hmx) fun t ht ↦
    tropHyperExpN_eq_piecePoly n hα m ⟨by linarith [ht.1], ht.2.trans hxm1⟩

/-! ### 4. Non-Negativity, Monotonicity, Entireness, Exact Degree, and Hyper-Order -/

/-- `e_{n, α}(x) ≥ 0` for all `x ∈ ℝ` whenever `α > 1`. -/
theorem tropHyperExpN_nonneg (n : ℕ) {α : ℝ} (hα : 1 < α) (x : ℝ) :
    0 ≤ tropHyperExpN n α x := by
  let m : ℤ := ⌊x⌋
  have hxm : (m : ℝ) ≤ x := Int.floor_le x
  have hxm1 : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hpow : 0 ≤ α ^ m := zpow_nonneg (by linarith) m
  have hfirst : 0 ≤ sgnRight x ^ (n + 1) * α ^ m * (x ^ n - (m : ℝ) ^ n) := by
    rcases le_or_gt (0 : ℤ) m with hm | hm
    · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [sgnRight_nonneg (hmR.trans hxm), one_pow, one_mul]
      exact mul_nonneg hpow (sub_nonneg.mpr (pow_le_pow_left₀ hmR hxm n))
    · have hm1 : ((m + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
      rw [Int.cast_add, Int.cast_one] at hm1
      rw [sgnRight_neg (lt_of_lt_of_le hxm1 hm1), mul_right_comm]
      have hrew : (-1 : ℝ) ^ (n + 1) * (x ^ n - (m : ℝ) ^ n) = (-(m : ℝ)) ^ n - (-x) ^ n := by
        rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul (m : ℝ), mul_pow, mul_pow, pow_succ]; ring
      rw [hrew]
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) n)) hpow
  rw [tropHyperExpN_def]
  exact add_nonneg hfirst (tropHyperExpNTail_nonneg n hα m)

private lemma tropHyperExpN_mono_on_unit (n : ℕ) {α : ℝ} (hα : 1 < α) (m : ℤ) {x y : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) (hy : y ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1))
    (hxy : x ≤ y) : tropHyperExpN n α x ≤ tropHyperExpN n α y := by
  have hpow : 0 ≤ α ^ m := zpow_nonneg (by linarith) m
  rw [tropHyperExpN_eq_piecePoly n hα m hx, tropHyperExpN_eq_piecePoly n hα m hy]
  simp only [hyperExpPiecePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine add_le_add (?_ : sgnRight (m : ℝ) ^ (n + 1) * α ^ m * x ^ n ≤
    sgnRight (m : ℝ) ^ (n + 1) * α ^ m * y ^ n) le_rfl
  rcases le_or_gt (0 : ℤ) m with hm | hm
  · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [sgnRight_nonneg hmR, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hmR.trans hx.1) hxy n) hpow
  · have hm1 : ((m + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
    rw [Int.cast_add, Int.cast_one] at hm1
    have hneg : ∀ t : ℝ, (-1 : ℝ) ^ (n + 1) * t ^ n = -((-t) ^ n) := fun t ↦ by
      rw [neg_eq_neg_one_mul t, mul_pow, pow_succ]; ring
    rw [sgnRight_neg (Int.cast_lt_zero.mpr hm), mul_right_comm, mul_right_comm _ (α ^ m),
      hneg x, hneg y]
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) n)) hpow

/-- `e_{n, α}` is non-decreasing on `ℝ` for `α > 1`. -/
theorem tropHyperExpN_monotone (n : ℕ) {α : ℝ} (hα : 1 < α) :
    Monotone (tropHyperExpN n α) := by
  have hint : ∀ (m : ℤ) (d : ℕ), tropHyperExpN n α (m : ℝ) ≤ tropHyperExpN n α ((m + d : ℤ) : ℝ) :=
    fun m d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        refine ih.trans ?_
        have hstep := tropHyperExpN_mono_on_unit n hα (m + d) ⟨le_rfl, by linarith⟩
          ⟨by linarith, le_rfl⟩ (by linarith)
        push_cast at hstep ⊢; simpa [add_assoc] using hstep
  intro x y hxy
  rcases eq_or_lt_of_le (Int.floor_mono hxy) with hEq | hlt
  · exact tropHyperExpN_mono_on_unit n hα ⌊x⌋ ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
      ⟨hEq ▸ Int.floor_le y, hEq ▸ (Int.lt_floor_add_one y).le⟩ hxy
  · have h1 := tropHyperExpN_mono_on_unit n hα ⌊x⌋ ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
      ⟨by linarith, le_rfl⟩ (Int.lt_floor_add_one x).le
    have h2 := tropHyperExpN_mono_on_unit n hα ⌊y⌋ ⟨le_rfl, by linarith⟩
      ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩ (Int.floor_le y)
    have h3 : tropHyperExpN n α ((⌊x⌋ : ℝ) + 1) ≤ tropHyperExpN n α (⌊y⌋ : ℝ) := by
      have hcast := hint (⌊x⌋ + 1) (⌊y⌋ - (⌊x⌋ + 1)).toNat
      have hsub : (⌊x⌋ + 1 : ℤ) + ((⌊y⌋ - (⌊x⌋ + 1)).toNat : ℤ) = ⌊y⌋ := by omega
      rw [hsub] at hcast; simpa [Int.cast_add, Int.cast_one] using hcast
    exact h1.trans (h3.trans h2)

private lemma isPiecewisePolyOn_hyperExpN_int (n : ℕ) {α : ℝ} (hα : 1 < α) (a : ℤ) (d : ℕ) :
    IsPiecewisePolyOn n (tropHyperExpN n α) (a : ℝ) ((a + d : ℤ) : ℝ) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact ⟨(hyperExpPiecePoly n α a).continuous.continuousOn.congr fun t ht ↦
        tropHyperExpN_eq_piecePoly n hα a ⟨ht.1, by linarith [ht.2]⟩,
      fun h ↦ absurd h (lt_irrefl _)⟩
  | succ d ih =>
    have hstep : IsPiecewisePolyOn n (tropHyperExpN n α) ((a + d : ℤ) : ℝ)
        (((a + d : ℤ) : ℝ) + 1) :=
      ⟨(hyperExpPiecePoly n α (a + d)).continuous.continuousOn.congr fun t ht ↦
          tropHyperExpN_eq_piecePoly n hα (a + d) ht, fun _ ↦
        ⟨1, fun i ↦ if i = 0 then ((a + d : ℤ) : ℝ) else ((a + d : ℤ) : ℝ) + 1,
          fun _ ↦ hyperExpPiecePoly n α (a + d), rfl, rfl,
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
          fun i ↦ ⟨hyperExpPiecePoly_natDegree_le n α (a + d), fun t ht ↦ by
            fin_cases i; exact tropHyperExpN_eq_piecePoly n hα (a + d) ht⟩⟩⟩
    have hjoin := ih.join (by push_cast; linarith) (by push_cast; linarith) hstep
    convert hjoin using 1; push_cast; ring

/-- `e_{n, α}` is `n`-th tropical meromorphic on `ℝ` for `α > 1`. -/
theorem tropHyperExpN_isTropicalMeromorphic (n : ℕ) {α : ℝ} (hα : 1 < α) :
    IsTropicalMeromorphic n (tropHyperExpN n α) := by
  have hpw : ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn n (tropHyperExpN n α) a b := fun a b hab ↦ by
    have hle : (⌊a⌋ : ℤ) ≤ ⌈b⌉ :=
      Int.cast_le (R := ℝ).mp ((Int.floor_le a).trans (hab.trans (Int.le_ceil b)))
    have hsub : ⌊a⌋ + ((⌈b⌉ - ⌊a⌋).toNat : ℤ) = ⌈b⌉ := by omega
    have hbig := isPiecewisePolyOn_hyperExpN_int n hα ⌊a⌋ (⌈b⌉ - ⌊a⌋).toNat
    rw [hsub] at hbig; exact hbig.mono (Int.floor_le a) (Int.le_ceil b)
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, hpw⟩
  exact (hpw (x - 1) (x + 1) (by linarith)).continuousOn.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

private lemma iterate_derivative_C_mul_X_pow_add_C (c d : ℝ) (n j : ℕ) (hj : 1 ≤ j)
    (x : ℝ) :
    (Polynomial.derivative^[j] (Polynomial.C c * Polynomial.X ^ n + Polynomial.C d)).eval x /
        (j.factorial : ℝ) =
      c * (n.choose j : ℝ) * x ^ (n - j) := by
  have hlin : Polynomial.derivative^[j] (Polynomial.C c * Polynomial.X ^ n + Polynomial.C d) =
      Polynomial.C c * Polynomial.derivative^[j] (Polynomial.X ^ n) := by
    rw [iterate_map_add Polynomial.derivative, Polynomial.iterate_derivative_C hj, add_zero,
      ← Polynomial.smul_eq_C_mul, Polynomial.iterate_derivative_smul, Polynomial.smul_eq_C_mul]
  rw [hlin, Polynomial.iterate_derivative_X_pow_eq_smul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hdesc : (n.descFactorial j : ℝ) = (n.choose j : ℝ) * (j.factorial : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n j).trans (mul_comm _ _)
  rw [hdesc]; field_simp [hfact]

/-- Exact multiplicity jump of `e_{n, α}` at every integer `m : ℤ` and `1 ≤ j ≤ n`. -/
theorem tropHyperExpN_tropJump_int {n j : ℕ} (hj : j ∈ Set.Icc 1 n) {α : ℝ} (hα : 1 < α) (m : ℤ) :
    tropJump (tropHyperExpN n α) j (m : ℝ) =
      (n.choose j : ℝ) * |(m : ℝ)| ^ (n - j) * α ^ (m - 1) * (α - 1) := by
  have hαp : 0 < α := by linarith
  have hjn : j ≤ n := hj.2
  rw [tropJump_def, tropHyperExpN_rightPoly n hα (m : ℝ), tropHyperExpN_leftPoly n hα (m : ℝ),
    Int.floor_intCast, Int.ceil_intCast, sub_div, mul_div_assoc, mul_div_assoc,
    iterate_derivative_C_mul_X_pow_add_C _ _ n j hj.1 (m : ℝ),
    iterate_derivative_C_mul_X_pow_add_C _ _ n j hj.1 (m : ℝ)]
  have hneg_pow : (-1 : ℝ) ^ (j + 1 + (n + 1)) = (-1 : ℝ) ^ (n - j) := by
    calc (-1 : ℝ) ^ (j + 1 + (n + 1))
        = (-1 : ℝ) ^ (2 * (j + 1) + (n - j)) := by congr 1; omega
      _ = (-1 : ℝ) ^ (2 * (j + 1)) * (-1 : ℝ) ^ (n - j) := pow_add _ _ _
      _ = (-1 : ℝ) ^ (n - j) := by rw [(even_two_mul (j + 1)).neg_one_pow, one_mul]
  have hpowR : sgnRight (m : ℝ) ^ (j + 1) * sgnRight (m : ℝ) ^ (n + 1) * (m : ℝ) ^ (n - j) =
      |(m : ℝ)| ^ (n - j) := by
    rcases le_or_gt (0 : ℤ) m with hm | hm
    · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [sgnRight_nonneg hmR, one_pow, one_pow, one_mul, one_mul, abs_of_nonneg hmR]
    · have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
      rw [sgnRight_neg hmR, ← pow_add, hneg_pow, abs_of_neg hmR, neg_eq_neg_one_mul (m : ℝ),
        mul_pow]
  have hpowL : sgnLeft (m : ℝ) ^ (j + 1) * sgnLeft (m : ℝ) ^ (n + 1) * (m : ℝ) ^ (n - j) =
      |(m : ℝ)| ^ (n - j) := by
    rcases lt_or_ge (0 : ℤ) m with hm | hm
    · have hmR : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm
      rw [sgnLeft_pos hmR, one_pow, one_pow, one_mul, one_mul, abs_of_pos hmR]
    · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
      rw [sgnLeft_nonpos hmR, ← pow_add, hneg_pow, abs_of_nonpos hmR, neg_eq_neg_one_mul (m : ℝ),
        mul_pow]
  have hzm : α ^ m = α ^ (m - 1) * α := by rw [zpow_sub_one₀ hαp.ne']; field_simp [hαp.ne']
  calc sgnRight (m : ℝ) ^ (j + 1) *
        (sgnRight (m : ℝ) ^ (n + 1) * α ^ m * (n.choose j : ℝ) * (m : ℝ) ^ (n - j)) -
      sgnLeft (m : ℝ) ^ (j + 1) *
        (sgnLeft (m : ℝ) ^ (n + 1) * α ^ (m - 1) * (n.choose j : ℝ) * (m : ℝ) ^ (n - j))
      = (n.choose j : ℝ) * (sgnRight (m : ℝ) ^ (j + 1) * sgnRight (m : ℝ) ^ (n + 1) *
          (m : ℝ) ^ (n - j)) * α ^ m -
        (n.choose j : ℝ) * (sgnLeft (m : ℝ) ^ (j + 1) * sgnLeft (m : ℝ) ^ (n + 1) *
          (m : ℝ) ^ (n - j)) * α ^ (m - 1) := by ring
    _ = (n.choose j : ℝ) * |(m : ℝ)| ^ (n - j) * (α ^ (m - 1) * α) -
        (n.choose j : ℝ) * |(m : ℝ)| ^ (n - j) * α ^ (m - 1) := by rw [hpowR, hpowL, hzm]
    _ = (n.choose j : ℝ) * |(m : ℝ)| ^ (n - j) * α ^ (m - 1) * (α - 1) := by ring

/-- Multiplicity jumps of `e_{n, α}` vanish at every non-integer real point. -/
theorem tropHyperExpN_tropJump_nonint (n j : ℕ) {α : ℝ} (hα : 1 < α) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ (m : ℝ)) : tropJump (tropHyperExpN n α) j x = 0 := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hceil : ⌈x⌉ - 1 = ⌊x⌋ := by
    have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx ⌊x⌋).symm
    have hceil_eq : ⌈x⌉ = ⌊x⌋ + 1 := Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; exact (Int.lt_floor_add_one x).le⟩
    omega
  have hr_eq_l : rightPoly (tropHyperExpN n α) x = leftPoly (tropHyperExpN n α) x := by
    rw [tropHyperExpN_rightPoly n hα x, tropHyperExpN_leftPoly n hα x, hceil,
      sgnRight_eq_sgnLeft_of_ne_zero hx0]
  rw [tropJump_eq_polyDerivJump_of_ne_zero _ j hx0, polyDerivJump_eq_zero_of_eq hr_eq_l, mul_zero]

/-- `e_{n, α}` is an `n`-th tropical entire function for `α > 1`. -/
theorem tropHyperExpN_isTropicalEntire (n : ℕ) {α : ℝ} (hα : 1 < α) :
    IsTropicalEntire n (tropHyperExpN n α) := by
  refine ⟨tropHyperExpN_isTropicalMeromorphic n hα, fun x j hj ↦ ?_⟩
  by_cases hint : ∃ m : ℤ, x = (m : ℝ)
  · rcases hint with ⟨m, rfl⟩
    rw [tropHyperExpN_tropJump_int hj hα m]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _))
      (zpow_nonneg (by linarith) _)) (by linarith)
  · push Not at hint
    rw [tropHyperExpN_tropJump_nonint n j hα hint]

/-- `e_{n, α}` has exact tropical degree `n` for `α > 1`. -/
theorem tropHyperExpN_exactDeg (n : ℕ) {α : ℝ} (hα : 1 < α) :
    HasExactTropDegree n (tropHyperExpN n α) := by
  refine ⟨tropHyperExpN_isTropicalMeromorphic n hα, 0, ?_⟩
  rw [tropHyperExpN_rightPoly n hα 0]
  simp only [sgnRight_zero, one_pow, Int.floor_zero, zpow_zero, one_mul, Int.cast_zero,
    Polynomial.C_1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]

/-- Lower and upper bounds for `T(r, e_{n, α})` for `r ≥ 2`, `n ≥ 1`, `α > 1`. -/
private lemma tropHyperExpN_char_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 < α) {r : ℝ}
    (hr : 2 ≤ r) :
    r ^ (n - 1) / 2 * (α ^ (⌊r⌋ - 1 : ℤ) - 1) + tropHyperExpN n α 0 ≤
      tropChar n (tropHyperExpN n α) r ∧
    tropChar n (tropHyperExpN n α) r ≤
      (n : ℝ) * r ^ n / 2 * α ^ (⌊r⌋ : ℤ) + tropHyperExpN n α 0 := by
  classical
  have hαp : 0 < α := by linarith
  have hr_pos : 0 < r := by linarith
  have hmer := (tropHyperExpN_isTropicalEntire n hα).isTropicalMeromorphic
  have hT_eq : tropChar n (tropHyperExpN n α) r =
      (∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropHyperExpN n α)) j r) +
        tropHyperExpN n α 0 := by
    have hprox0 : tropProximity (tropInv (tropHyperExpN n α)) r = 0 := by
      rw [tropProximity_def, tropInv_apply, tropInv_apply,
        max_eq_right (neg_nonpos.mpr (tropHyperExpN_nonneg n hα r)),
        max_eq_right (neg_nonpos.mpr (tropHyperExpN_nonneg n hα (-r)))]
      ring
    rw [tropJensenFormula hmer hr_pos, tropChar_def, hprox0, zero_add]
  let N : ℤ := ⌊r⌋
  have hN_ge2 : 2 ≤ N := Int.le_floor.mpr (by exact_mod_cast hr)
  let I : Finset ℤ := Finset.Icc (-N) N
  let S : Finset ℝ := I.image (fun m : ℤ ↦ (m : ℝ))
  have hS : ∀ j ∈ Set.Icc 1 n, ∀ x ∈ Set.Ioo (-r) r,
      tropJump (tropInv (tropHyperExpN n α)) j x < 0 → x ∈ S := fun j _ x hx hlt ↦ by
    have hint : ∃ m : ℤ, x = (m : ℝ) := by
      by_contra hno; push Not at hno
      change tropJump (-tropHyperExpN n α) j x < 0 at hlt
      rw [tropJump_neg, tropHyperExpN_tropJump_nonint n j hα hno, neg_zero] at hlt
      exact lt_irrefl 0 hlt
    rcases hint with ⟨m, rfl⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hx.2.le⟩, rfl⟩
    have hmn : -m ≤ N := Int.le_floor.mpr (by push_cast; linarith [hx.1])
    omega
  have hsum_j : ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropHyperExpN n α)) j r =
      ((α - 1) / 2) * ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
        α ^ (m - 1) * (r ^ n - |(m : ℝ)| ^ n) := by
    have hflt : S.filter (fun x ↦ -r < x ∧ x < r) =
        (I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r)).image (fun m : ℤ ↦ (m : ℝ)) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_image]; constructor
      · rintro ⟨⟨m, hm, rfl⟩, h1, h2⟩; exact ⟨m, ⟨hm, h1, h2⟩, rfl⟩
      · rintro ⟨m, ⟨hm, h1, h2⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, h1, h2⟩
    calc ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropHyperExpN n α)) j r
        = (∑ j ∈ Finset.Icc 1 n,
            ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
              (n.choose j : ℝ) * |(m : ℝ)| ^ (n - j) * α ^ (m - 1) * (α - 1) *
                (r - |(m : ℝ)|) ^ j) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [tropCounting_eq_sum hmer.tropInv (Finset.mem_Icc.mp hj) r
            (hS j (Finset.mem_Icc.mp hj)), hflt,
            Finset.sum_image fun _ _ _ _ h ↦ Int.cast_injective h]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          change max (-tropJump (-tropHyperExpN n α) j (m : ℝ)) 0 * (r - |(m : ℝ)|) ^ j = _
          rw [tropJump_neg, neg_neg, tropHyperExpN_tropJump_int (Finset.mem_Icc.mp hj) hα m,
            max_eq_left (by positivity)]
      _ = ((α - 1) / 2) * ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
            α ^ (m - 1) * ∑ j ∈ Finset.Icc 1 n,
              (n.choose j : ℝ) * |(m : ℝ)| ^ (n - j) * (r - |(m : ℝ)|) ^ j := by
          rw [Finset.sum_comm, div_mul_eq_mul_div, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = ((α - 1) / 2) * ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
            α ^ (m - 1) * (r ^ n - |(m : ℝ)| ^ n) := by
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
          have hbin := add_pow (r - |(m : ℝ)|) |(m : ℝ)| n
          rw [sub_add_cancel, Finset.sum_range_succ'] at hbin
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
            mul_one] at hbin
          have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
          rw [hIcc, Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
          have hcomm : ∑ x ∈ Finset.range n,
              (n.choose (x + 1) : ℝ) * |(m : ℝ)| ^ (n - (x + 1)) * (r - |(m : ℝ)|) ^ (x + 1) =
              ∑ x ∈ Finset.range n,
                (r - |(m : ℝ)|) ^ (x + 1) * |(m : ℝ)| ^ (n - (x + 1)) * (n.choose (x + 1) : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
          linarith
  have hgeom_factor : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      r ^ (n - 1) * (r - x) ≤ r ^ n - x ^ n ∧ r ^ n - x ^ n ≤ (n : ℝ) * r ^ (n - 1) * (r - x) := by
    intro x hx hxr
    have hfac : r ^ n - x ^ n = (r - x) * ∑ k ∈ Finset.range n, r ^ k * x ^ (n - 1 - k) := by
      linarith [geom_sum₂_mul r x n]
    have hlo : r ^ (n - 1) ≤ ∑ k ∈ Finset.range n, r ^ k * x ^ (n - 1 - k) := by
      simpa using Finset.single_le_sum (f := fun k ↦ r ^ k * x ^ (n - 1 - k))
        (fun k _ ↦ mul_nonneg (pow_nonneg hr_pos.le k) (pow_nonneg hx _))
        (Finset.mem_range.mpr (by omega : n - 1 < n))
    have hhi : ∑ k ∈ Finset.range n, r ^ k * x ^ (n - 1 - k) ≤ (n : ℝ) * r ^ (n - 1) := by
      calc ∑ k ∈ Finset.range n, r ^ k * x ^ (n - 1 - k)
          ≤ ∑ _ ∈ Finset.range n, r ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            calc r ^ k * x ^ (n - 1 - k)
                ≤ r ^ k * r ^ (n - 1 - k) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxr _) (pow_nonneg hr_pos.le k)
              _ = r ^ (n - 1) := by rw [← pow_add, show k + (n - 1 - k) = n - 1 by omega]
        _ = (n : ℝ) * r ^ (n - 1) := by simp
    rw [hfac]
    exact ⟨by nlinarith [sub_nonneg.mpr hxr], by nlinarith [sub_nonneg.mpr hxr]⟩
  rw [hT_eq, hsum_j]
  constructor
  · have hsub_I : Finset.Icc (1 : ℤ) (N - 1) ⊆
        I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r) := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      have hNr : (N : ℝ) ≤ r := Int.floor_le r
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        linarith
      · have : (m : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast h2
        linarith
    have hlo1 : (α ^ (N - 1) - 1) / (α - 1) ≤
        ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
          α ^ (m - 1) * (r - |(m : ℝ)|) := by
      have hgeom : (α ^ (N - 1) - 1) / (α - 1) = ∑ k ∈ Finset.range (N - 1).toNat, α ^ k := by
        rw [geom_sum_eq (ne_of_gt hα), ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      have hsum_Icc : ∑ k ∈ Finset.range (N - 1).toNat, α ^ k =
          ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1), α ^ (m - 1) := by
        refine Finset.sum_bij (fun k _ ↦ (k : ℤ) + 1) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          exact ⟨(m - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; simp
      rw [hgeom, hsum_Icc]
      calc ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1), α ^ (m - 1)
          ≤ ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1), α ^ (m - 1) * (r - |(m : ℝ)|) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
            have hm_pos : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
            have hNr : (N : ℝ) ≤ r := Int.floor_le r
            have hmN : (m : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast h2
            exact le_mul_of_one_le_right (zpow_nonneg hαp.le _)
              (by rw [abs_of_nonneg hm_pos]; linarith)
        _ ≤ ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
              α ^ (m - 1) * (r - |(m : ℝ)|) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun m hm _ ↦
              mul_nonneg (zpow_nonneg hαp.le _)
                (sub_nonneg.mpr (abs_lt.mpr (Finset.mem_filter.mp hm).2).le)
    have hlo2 : r ^ (n - 1) * ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
          α ^ (m - 1) * (r - |(m : ℝ)|) ≤
        ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
          α ^ (m - 1) * (r ^ n - |(m : ℝ)| ^ n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hgf := (hgeom_factor |(m : ℝ)| (abs_nonneg _)
        (abs_lt.mpr (Finset.mem_filter.mp hm).2).le).1
      calc r ^ (n - 1) * (α ^ (m - 1) * (r - |(m : ℝ)|))
          = α ^ (m - 1) * (r ^ (n - 1) * (r - |(m : ℝ)|)) := by ring
        _ ≤ α ^ (m - 1) * (r ^ n - |(m : ℝ)| ^ n) :=
            mul_le_mul_of_nonneg_left hgf (zpow_nonneg hαp.le _)
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hlo1 (pow_nonneg hr_pos.le _)).trans hlo2)
      (by linarith : (0 : ℝ) ≤ (α - 1) / 2)
    have hcancel : (α - 1) / 2 * (r ^ (n - 1) * ((α ^ (N - 1) - 1) / (α - 1))) =
        r ^ (n - 1) / 2 * (α ^ (N - 1) - 1) := by field_simp [show α - 1 ≠ 0 by linarith]
    linarith
  · have hhi1 : ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
          α ^ (m - 1) * (r ^ n - |(m : ℝ)| ^ n) ≤
        (n : ℝ) * r ^ n * ∑ m ∈ I, α ^ (m - 1) := by
      calc ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
            α ^ (m - 1) * (r ^ n - |(m : ℝ)| ^ n)
          ≤ ∑ m ∈ I.filter (fun m : ℤ ↦ -r < (m : ℝ) ∧ (m : ℝ) < r),
              α ^ (m - 1) * ((n : ℝ) * r ^ n) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hgf := (hgeom_factor |(m : ℝ)| (abs_nonneg _)
              (abs_lt.mpr (Finset.mem_filter.mp hm).2).le).2
            have hrn : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
            have hle : r ^ n - |(m : ℝ)| ^ n ≤ (n : ℝ) * r ^ n := by
              calc r ^ n - |(m : ℝ)| ^ n
                  ≤ (n : ℝ) * r ^ (n - 1) * (r - |(m : ℝ)|) := hgf
                _ ≤ (n : ℝ) * r ^ (n - 1) * r :=
                    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (m : ℝ)]) (by positivity)
                _ = (n : ℝ) * r ^ n := by rw [mul_assoc, hrn]
            exact mul_le_mul_of_nonneg_left hle (zpow_nonneg hαp.le _)
        _ ≤ ∑ m ∈ I, α ^ (m - 1) * ((n : ℝ) * r ^ n) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦
              mul_nonneg (zpow_nonneg hαp.le _) (by positivity)
        _ = (n : ℝ) * r ^ n * ∑ m ∈ I, α ^ (m - 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hhi2 : ∑ m ∈ I, α ^ (m - 1) ≤ α ^ N / (α - 1) := by
      have hαabs : 1 < |α| := by rwa [abs_of_pos hαp]
      have hsumm : Summable (fun k : ℕ ↦ α ^ (N - 1 - (k : ℤ))) := by
        have hnorm : ‖α⁻¹‖ < 1 := by
          rw [norm_inv, Real.norm_eq_abs, abs_of_pos hαp]; exact inv_lt_one_of_one_lt₀ hα
        refine ((summable_geometric_of_norm_lt_one hnorm).mul_left (α ^ (N - 1))).congr fun k ↦ ?_
        symm
        rw [zpow_sub₀ hαp.ne', zpow_natCast, inv_pow, div_eq_mul_inv]
      let K : Finset ℕ := Finset.range (2 * N + 1).toNat
      have hbij : ∑ m ∈ I, α ^ (m - 1) = ∑ k ∈ K, α ^ (N - 1 - (k : ℤ)) := by
        refine Finset.sum_bij (fun m _ ↦ (N - m).toNat) ?_ ?_ ?_ ?_
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ h
          rcases Finset.mem_Icc.mp hm₁ with ⟨_, h12⟩; rcases Finset.mem_Icc.mp hm₂ with ⟨_, h22⟩
          omega
        · intro k hk; have := Finset.mem_range.mp hk
          exact ⟨N - (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨_, h2⟩; congr 1; omega
      rw [hbij, ← tsum_zpow_sub_one_sub hαabs N]
      exact hsumm.sum_le_tsum K fun _ _ ↦ zpow_nonneg hαp.le _
    have hmul := mul_le_mul_of_nonneg_left
      (hhi1.trans (mul_le_mul_of_nonneg_left hhi2 (by positivity)))
      (by linarith : (0 : ℝ) ≤ (α - 1) / 2)
    have hcancel : (α - 1) / 2 * ((n : ℝ) * r ^ n * (α ^ N / (α - 1))) =
        (n : ℝ) * r ^ n / 2 * α ^ N := by field_simp [show α - 1 ≠ 0 by linarith]
    linarith

/-- The $n$-th tropical hyper-exponential function `e_{n, α}` (`n ≥ 1`, `α > 1`) has unit
hyper-order `tropHyperOrder n (tropHyperExpN n α) = 1`. -/
theorem tropHyperExpN_hyperOrder {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 < α) :
    tropHyperOrder n (tropHyperExpN n α) = 1 := by
  have hαp : 0 < α := by linarith
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have hle_one : tropHyperOrder n (tropHyperExpN n α) ≤ 1 := by
    rw [tropHyperOrder_def, ← ENNReal.ofReal_one,
      MeasureTheory.logHyperOrder_le_ofReal_iff zero_le_one]
    intro ρ' hρ'
    have hlog_o : Filter.Tendsto
        (fun r : ℝ ↦ Real.log ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) / r)
        Filter.atTop (𝓝 0) := by
      let C : ℝ := (n : ℝ) + tropHyperExpN n α 0 + 1
      have hC_pos : 0 < C := by
        have := tropHyperExpN_nonneg n hα 0; dsimp only [C]; positivity
      have hle_ev : ∀ᶠ r : ℝ in Filter.atTop,
          Real.log ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) / r ≤
            (Real.log C + (n : ℝ) * Real.log r) / r := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        have h0 := tropHyperExpN_nonneg n hα 0
        have hrn1 : 1 ≤ r ^ n := one_le_pow₀ hr
        have hlog_le : Real.log ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) ≤
            Real.log (C * r ^ n) :=
          Real.log_le_log (by positivity) (by dsimp only [C]; nlinarith)
        rw [Real.log_mul hC_pos.ne' (pow_pos (by linarith) n).ne', Real.log_pow] at hlog_le
        exact div_le_div_of_nonneg_right hlog_le (by linarith)
      have hnn_ev : ∀ᶠ r : ℝ in Filter.atTop,
          0 ≤ Real.log ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) / r := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        have h0 := tropHyperExpN_nonneg n hα 0
        exact div_nonneg (Real.log_nonneg (by
          linarith [show (0 : ℝ) ≤ (n : ℝ) * r ^ n / 2 by positivity])) (by linarith)
      have htend_rhs : Filter.Tendsto (fun r : ℝ ↦ (Real.log C + (n : ℝ) * Real.log r) / r)
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun r : ℝ ↦ Real.log C / r) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have h2 : Filter.Tendsto (fun r : ℝ ↦ (n : ℝ) * (Real.log r / r)) Filter.atTop (𝓝 0) := by
          simpa [mul_zero] using
            (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (n : ℝ)
        simpa [add_div, mul_div_assoc] using h1.add h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hnn_ev hle_ev
    have h1_ev : ∀ᶠ r : ℝ in Filter.atTop,
        Real.log ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) / r ≤ Real.log α :=
      (hlog_o.eventually (Iio_mem_nhds hlogα)).mono fun _ h ↦ le_of_lt h
    have h2_ev : ∀ᶠ r : ℝ in Filter.atTop,
        Real.log (2 * Real.log α) ≤ (ρ' - 1) * Real.log r :=
      (Filter.Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop).eventually_ge_atTop _
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), h1_ev, h2_ev] with r hr h1 h2
    have hT_nn := tropChar_nonneg (tropHyperExpN_isTropicalEntire n hα).isTropicalMeromorphic r
    have hT_hi := (tropHyperExpN_char_bounds hn hα hr).2
    have hr_pos : 0 < r := by linarith
    have hαfl_ge1 : (1 : ℝ) ≤ α ^ (⌊r⌋ : ℤ) := by
      rw [← Int.toNat_of_nonneg (Int.floor_nonneg.mpr hr_pos.le), zpow_natCast]
      exact one_le_pow₀ hα.le
    have hαfl_le : α ^ (⌊r⌋ : ℤ) ≤ Real.exp (Real.log α * r) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hαp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Int.floor_le r) hlogα.le)
    have h0 := tropHyperExpN_nonneg n hα 0
    have hA_ge1 : 1 ≤ (n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1 := by
      linarith [show (0 : ℝ) ≤ (n : ℝ) * r ^ n / 2 by positivity]
    have hT_le_prod : tropChar n (tropHyperExpN n α) r ≤
        ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) * Real.exp (Real.log α * r) :=
      calc tropChar n (tropHyperExpN n α) r
          ≤ (n : ℝ) * r ^ n / 2 * α ^ (⌊r⌋ : ℤ) + tropHyperExpN n α 0 := hT_hi
        _ ≤ ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) * α ^ (⌊r⌋ : ℤ) := by nlinarith
        _ ≤ ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) * Real.exp (Real.log α * r) :=
            mul_le_mul_of_nonneg_left hαfl_le (by linarith)
    have hpos1 : Real.posLog (tropChar n (tropHyperExpN n α) r) ≤ 2 * Real.log α * r := by
      have hprod_ge1 : 1 ≤ ((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) *
          Real.exp (Real.log α * r) :=
        one_le_mul_of_one_le_of_one_le hA_ge1 (Real.one_le_exp (by positivity))
      have hlog_p : Real.posLog (tropChar n (tropHyperExpN n α) r) ≤
          Real.log (((n : ℝ) * r ^ n / 2 + tropHyperExpN n α 0 + 1) *
            Real.exp (Real.log α * r)) :=
        (Real.posLog_le_posLog (by linarith) hT_le_prod).trans_eq
          (Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hprod_ge1))
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog_p
      linarith [(div_le_iff₀ hr_pos).mp h1]
    have hpos2 : Real.posLog (Real.posLog (tropChar n (tropHyperExpN n α) r)) ≤
        Real.posLog (2 * Real.log α * r) :=
      Real.posLog_le_posLog
        (by linarith [Real.posLog_nonneg (x := tropChar n (tropHyperExpN n α) r)]) hpos1
    rcases le_or_gt (2 * Real.log α * r) 1 with hsmall | hbig
    · have hzero : Real.posLog (2 * Real.log α * r) = 0 := by
        rw [Real.posLog_eq_log_max_one (by positivity), max_eq_left hsmall, Real.log_one]
      rw [hzero] at hpos2
      exact hpos2.trans (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    · have hpl : Real.posLog (2 * Real.log α * r) = Real.log (2 * Real.log α * r) :=
        Real.posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact hbig.le)
      rw [hpl, Real.log_mul (by positivity) hr_pos.ne'] at hpos2
      linarith
  have hge_one : 1 ≤ tropHyperOrder n (tropHyperExpN n α) := by
    rw [tropHyperOrder_def, MeasureTheory.logHyperOrder_def]
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨q, hq_gt, hq_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hq_lt1 : (q : ℝ) < 1 := by
      have h := hq_lt
      rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h
    refine lt_of_lt_of_le hq_gt
      (Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_))
    have h1_ev : ∀ᶠ r : ℝ in Filter.atTop,
        2 * Real.log 2 + 2 * Real.log α ≤ (Real.log α / 2) * r :=
      (Filter.Tendsto.const_mul_atTop (half_pos hlogα) Filter.tendsto_id).eventually_ge_atTop _
    have h3_ev : ∀ᶠ r : ℝ in Filter.atTop,
        Real.log (2 / Real.log α) ≤ (1 - (q : ℝ)) * Real.log r :=
      (Filter.Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop).eventually_ge_atTop _
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), h1_ev,
      Filter.eventually_ge_atTop (2 / Real.log α), h3_ev] with r hr h1 h2 h3
    have hr_pos : 0 < r := by linarith
    have hT_lo := (tropHyperExpN_char_bounds hn hα (show (2 : ℝ) ≤ r by linarith)).1
    have hα_exp : Real.exp (Real.log α * (r - 2)) ≤ α ^ (⌊r⌋ - 1 : ℤ) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hαp]
      have hfl : r - 2 ≤ ((⌊r⌋ - 1 : ℤ) : ℝ) := by push_cast; linarith [Int.lt_floor_add_one r]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfl hlogα.le)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hα_ge2 : 2 ≤ α ^ (⌊r⌋ - 1 : ℤ) :=
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp (Real.log α * (r - 2)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ α ^ (⌊r⌋ - 1 : ℤ) := hα_exp
    have hrn1 : 1 ≤ r ^ (n - 1) := one_le_pow₀ (by linarith)
    have h0 := tropHyperExpN_nonneg n hα 0
    have hT_ge : Real.exp ((Real.log α / 2) * r) ≤ tropChar n (tropHyperExpN n α) r := by
      have hhalf : α ^ (⌊r⌋ - 1 : ℤ) / 4 ≤ r ^ (n - 1) / 2 * (α ^ (⌊r⌋ - 1 : ℤ) - 1) := by
        nlinarith
      have hexp4 : Real.exp ((Real.log α / 2) * r) ≤ Real.exp (Real.log α * (r - 2)) / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
          show (4 : ℝ) = Real.exp (Real.log 4) from (Real.exp_log (by norm_num)).symm,
          ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      linarith
    have hlog1 : (Real.log α / 2) * r ≤ Real.posLog (tropChar n (tropHyperExpN n α) r) := by
      have hexp_ge1 : 1 ≤ Real.exp ((Real.log α / 2) * r) := Real.one_le_exp (by positivity)
      calc (Real.log α / 2) * r
          = Real.posLog (Real.exp ((Real.log α / 2) * r)) := by
            rw [Real.posLog_eq_log (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_ge1),
              Real.log_exp]
        _ ≤ Real.posLog (tropChar n (tropHyperExpN n α) r) :=
            Real.posLog_le_posLog (by linarith) hT_ge
    have hge1 : 1 ≤ (Real.log α / 2) * r := by
      have := mul_le_mul_of_nonneg_left h2 (half_pos hlogα).le
      have hsimp : Real.log α / 2 * (2 / Real.log α) = 1 := by field_simp [hlogα.ne']
      linarith
    have hlog2 : Real.log ((Real.log α / 2) * r) ≤
        Real.posLog (Real.posLog (tropChar n (tropHyperExpN n α) r)) :=
      (Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hge1)).symm.trans_le
        (Real.posLog_le_posLog (by linarith) hlog1)
    have hlog_split : Real.log ((Real.log α / 2) * r) = Real.log r - Real.log (2 / Real.log α) := by
      rw [Real.log_mul (by positivity) hr_pos.ne', Real.log_div (by norm_num) hlogα.ne',
        Real.log_div hlogα.ne' (by norm_num)]
      ring
    have hq_le : (q : ℝ) ≤
        Real.posLog (Real.posLog (tropChar n (tropHyperExpN n α) r)) / Real.log r :=
      (le_div_iff₀ (Real.log_pos (by linarith))).mpr (by linarith [hlog2, hlog_split, h3])
    calc (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (Real.posLog (Real.posLog (tropChar n (tropHyperExpN n α) r)) /
            Real.log r) := ENNReal.ofReal_le_ofReal hq_le
  exact le_antisymm hle_one hge_one

end Papers.arxiv_2602_03500
