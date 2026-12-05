module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33653.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Estimate and Lagrange Reduction for `n = 8`

This module formalizes Sections 5.1 and 5.2 of Mohammad Javaheri, "A new arrangement inequality
(revised and extended version)" (`arXiv:2610.33653v1`), together with the general $n$-variable
Lagrange reduction underlying Remark 5.3 for $n \le 7$.

## Main declarations

- `Papers.«arxiv-2610.33653».sumEven8`, `Papers.«arxiv-2610.33653».sumOdd8`,
  `Papers.«arxiv-2610.33653».sumSq8`, `Papers.«arxiv-2610.33653».sumPow32_8`,
  `Papers.«arxiv-2610.33653».kappa0`, `Papers.«arxiv-2610.33653».phi8`: `n = 8` functionals.
- `Papers.«arxiv-2610.33653».lem_spectral`: spectral upper bound with $\kappa = 1 / \sqrt{2}$.
- `Papers.«arxiv-2610.33653».holdsFor_eight_of_phi8_nonneg`,
  `Papers.«arxiv-2610.33653».eq_const_of_cyclicSum_one_one_eq_of_phi8`: transfer from $\Phi$ to
  `HoldsFor 1 1 8` and equality characterization.
- `Papers.«arxiv-2610.33653».phi8_comp_perm_fix_odd`,
  `Papers.«arxiv-2610.33653».phi8_comp_perm_fix_even`,
  `Papers.«arxiv-2610.33653».phi8_comp_cycNext`, `Papers.«arxiv-2610.33653».phi8_smul_sq`:
  parity-class symmetries and homogeneity of $\Phi$.
- `Papers.«arxiv-2610.33653».SatisfiesPropertyC`,
  `Papers.«arxiv-2610.33653».lem_lagrange_nonneg`,
  `Papers.«arxiv-2610.33653».lem_lagrange_eq`: Lemma 5.2 reduction to property $(\mathcal{C})$.
- `Papers.«arxiv-2610.33653».at_most_two_pos_of_max_sumSq`,
  `Papers.«arxiv-2610.33653».exists_at_most_two_pos_of_max_sumSq`: general $n$-variable
  reduction to at most two positive values (Remark 5.3 for $n = 7$).

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 5.1 (`\label{lem:spectral}`, `\label{eq:Phi}`, `\label{eq:Phipos}`): `sumEven8`,
  `sumOdd8`, `sumSq8`, `sumPow32_8`, `kappa0`, `phi8`, `lem_spectral`,
  `holdsFor_eight_of_phi8_nonneg`, `eq_const_of_cyclicSum_one_one_eq_of_phi8`, and symmetries.
- Section 5.2 (`\label{lem:lagrange}`): `SatisfiesPropertyC`, `lem_lagrange_nonneg`,
  `lem_lagrange_eq`.
- Section 5.3 (`\label{rem:n7}`): `at_most_two_pos_of_max_sumSq`,
  `exists_at_most_two_pos_of_max_sumSq`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### 1. Functionals and Basic Identities for `n = 8` -/

/-- Sum of even-indexed coordinates `x 0 + x 2 + x 4 + x 6` on `Fin 8 → ℝ`. -/
def sumEven8 (x : Fin 8 → ℝ) : ℝ := x 0 + x 2 + x 4 + x 6
lemma sumEven8_def (x : Fin 8 → ℝ) : sumEven8 x = x 0 + x 2 + x 4 + x 6 := rfl

/-- Sum of odd-indexed coordinates `x 1 + x 3 + x 5 + x 7` on `Fin 8 → ℝ`. -/
def sumOdd8 (x : Fin 8 → ℝ) : ℝ := x 1 + x 3 + x 5 + x 7
lemma sumOdd8_def (x : Fin 8 → ℝ) : sumOdd8 x = x 1 + x 3 + x 5 + x 7 := rfl

/-- Sum of squares `∑ i : Fin 8, x i ^ 2` on `Fin 8 → ℝ`. -/
def sumSq8 (x : Fin 8 → ℝ) : ℝ := ∑ i : Fin 8, x i ^ 2
lemma sumSq8_def (x : Fin 8 → ℝ) : sumSq8 x = ∑ i : Fin 8, x i ^ 2 := rfl

/-- Sum of `3 / 2` powers `∑ i : Fin 8, x i ^ (3 / 2 : ℝ)` on `Fin 8 → ℝ`. -/
noncomputable def sumPow32_8 (x : Fin 8 → ℝ) : ℝ := ∑ i : Fin 8, x i ^ (3 / 2 : ℝ)
lemma sumPow32_8_def (x : Fin 8 → ℝ) : sumPow32_8 x = ∑ i : Fin 8, x i ^ (3 / 2 : ℝ) := rfl

/-- Rational spectral upper bound `κ₀ = 99 / 140 > 1 / √2`. -/
noncomputable def kappa0 : ℝ := 99 / 140
lemma kappa0_def : kappa0 = 99 / 140 := rfl

/-- The objective functional `Φ(x)` from Section 5.1 for `n = 8`. -/
noncomputable def phi8 (x : Fin 8 → ℝ) : ℝ :=
  sumPow32_8 x ^ 2 - (∑ i : Fin 8, x i) *
    (kappa0 * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) + sumEven8 x * sumOdd8 x / 2)

lemma phi8_def (x : Fin 8 → ℝ) :
    phi8 x = sumPow32_8 x ^ 2 - (∑ i : Fin 8, x i) *
      (kappa0 * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) +
        sumEven8 x * sumOdd8 x / 2) := rfl

lemma sum_fin8_eq_sumEven8_add_sumOdd8 (x : Fin 8 → ℝ) :
    ∑ i : Fin 8, x i = sumEven8 x + sumOdd8 x := by
  rw [sumEven8_def, sumOdd8_def, Fin.sum_univ_eight]; ring

private lemma sumEven8_eq_sum_ite (x : Fin 8 → ℝ) :
    sumEven8 x = ∑ i : Fin 8, if i.val % 2 = 0 then x i else 0 := by
  rw [sumEven8_def, Fin.sum_univ_eight]; norm_num

private lemma sumOdd8_eq_sum_ite (x : Fin 8 → ℝ) :
    sumOdd8 x = ∑ i : Fin 8, if i.val % 2 = 1 then x i else 0 := by
  rw [sumOdd8_def, Fin.sum_univ_eight]; norm_num

private lemma sumSq8_sub_even_odd_eq (x : Fin 8 → ℝ) :
    4 * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) =
      ((x 0 - x 2) ^ 2 + (x 0 - x 4) ^ 2 + (x 0 - x 6) ^ 2 +
        (x 2 - x 4) ^ 2 + (x 2 - x 6) ^ 2 + (x 4 - x 6) ^ 2) +
      ((x 1 - x 3) ^ 2 + (x 1 - x 5) ^ 2 + (x 1 - x 7) ^ 2 +
        (x 3 - x 5) ^ 2 + (x 3 - x 7) ^ 2 + (x 5 - x 7) ^ 2) := by
  rw [sumSq8_def, sumEven8_def, sumOdd8_def, Fin.sum_univ_eight]; ring

/-- By Cauchy-Schwarz within each parity class, `sumSq8 x ≥ (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4`.
-/
lemma sumSq8_sub_even_odd_nonneg (x : Fin 8 → ℝ) :
    0 ≤ sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4 := by
  have h := sumSq8_sub_even_odd_eq x
  have hnonneg : 0 ≤ ((x 0 - x 2) ^ 2 + (x 0 - x 4) ^ 2 + (x 0 - x 6) ^ 2 +
      (x 2 - x 4) ^ 2 + (x 2 - x 6) ^ 2 + (x 4 - x 6) ^ 2) +
      ((x 1 - x 3) ^ 2 + (x 1 - x 5) ^ 2 + (x 1 - x 7) ^ 2 +
      (x 3 - x 5) ^ 2 + (x 3 - x 7) ^ 2 + (x 5 - x 7) ^ 2) := by positivity
  linarith

private lemma four_sq_const_of_sum_le_zero {a b c d : ℝ}
    (hle : (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
      (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 ≤ 0) : a = b ∧ a = c ∧ a = d := by
  have h : ∀ u v : ℝ, (u - v) ^ 2 ≤ 0 → u = v := fun u v huv ↦ by
    linarith [sq_eq_zero_iff.mp (le_antisymm huv (sq_nonneg _))]
  have h0 : 0 ≤ (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
  exact ⟨h a b (by linarith [sq_nonneg (a - c), sq_nonneg (a - d)]),
    h a c (by linarith [sq_nonneg (a - b), sq_nonneg (a - d)]),
    h a d (by linarith [sq_nonneg (a - b), sq_nonneg (a - c)])⟩

private lemma even_odd_const_of_sumSq8_sub_le_zero {x : Fin 8 → ℝ}
    (hle : sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4 ≤ 0) :
    (x 0 = x 2 ∧ x 0 = x 4 ∧ x 0 = x 6) ∧ (x 1 = x 3 ∧ x 1 = x 5 ∧ x 1 = x 7) := by
  have h := sumSq8_sub_even_odd_eq x
  set se := (x 0 - x 2) ^ 2 + (x 0 - x 4) ^ 2 + (x 0 - x 6) ^ 2 +
    (x 2 - x 4) ^ 2 + (x 2 - x 6) ^ 2 + (x 4 - x 6) ^ 2
  set so := (x 1 - x 3) ^ 2 + (x 1 - x 5) ^ 2 + (x 1 - x 7) ^ 2 +
    (x 3 - x 5) ^ 2 + (x 3 - x 7) ^ 2 + (x 5 - x 7) ^ 2
  have hse : 0 ≤ se := by positivity
  have hso : 0 ≤ so := by positivity
  exact ⟨four_sq_const_of_sum_le_zero (by linarith), four_sq_const_of_sum_le_zero (by linarith)⟩

/-! ### 2. Spectral Estimate and Reduction of `HoldsFor 1 1 8` -/

/-- Spectral upper bound with constant `1 / √2` for the cyclic bilinear sum on `Fin 8 → ℝ`. -/
theorem lem_spectral (x : Fin 8 → ℝ) :
    ∑ i : Fin 8, x i * x (cycNext i) ≤
      (1 / Real.sqrt 2) * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) +
        sumEven8 x * sumOdd8 x / 2 := by
  have hcyc : ∑ i : Fin 8, x i * x (cycNext i) =
      x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 +
        x 4 * x 5 + x 5 * x 6 + x 6 * x 7 + x 7 * x 0 := by
    have hc : ∀ k : Fin 8, cycNext k = ⟨(k.val + 1) % 8, Nat.mod_lt _ k.pos⟩ :=
      fun k ↦ Fin.ext (cycNext_val k)
    rw [Fin.sum_univ_eight]; simp [hc]
  set r := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hid :
      4 * r * ((1 / r) * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) +
          sumEven8 x * sumOdd8 x / 2 - ∑ i : Fin 8, x i * x (cycNext i)) =
        (x 0 + x 4 - x 2 - x 6) ^ 2 + (x 1 + x 5 - x 3 - x 7) ^ 2 +
          (r * (x 0 - x 4) - (x 1 - x 5 - x 3 + x 7)) ^ 2 +
          (r * (x 2 - x 6) - (x 1 - x 5 + x 3 - x 7)) ^ 2 := by
    rw [hcyc, sumSq8_def, sumEven8_def, sumOdd8_def, Fin.sum_univ_eight, one_div,
      show 4 * r * (r⁻¹ * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
        x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2) -
        ((x 0 + x 2 + x 4 + x 6) ^ 2 + (x 1 + x 3 + x 5 + x 7) ^ 2) / 4) +
        (x 0 + x 2 + x 4 + x 6) * (x 1 + x 3 + x 5 + x 7) / 2 -
        (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 +
          x 4 * x 5 + x 5 * x 6 + x 6 * x 7 + x 7 * x 0)) =
      4 * (r * r⁻¹) * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
        x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2) -
        ((x 0 + x 2 + x 4 + x 6) ^ 2 + (x 1 + x 3 + x 5 + x 7) ^ 2) / 4) +
        4 * r * ((x 0 + x 2 + x 4 + x 6) * (x 1 + x 3 + x 5 + x 7) / 2 -
        (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 +
          x 4 * x 5 + x 5 * x 6 + x 6 * x 7 + x 7 * x 0)) by ring, hmul]
    linear_combination (-((x 0 - x 4) ^ 2 + (x 2 - x 6) ^ 2)) * hr_sq
  have hnonneg : 0 ≤ 4 * r * ((1 / r) * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) +
      sumEven8 x * sumOdd8 x / 2 - ∑ i : Fin 8, x i * x (cycNext i)) := by rw [hid]; positivity
  linarith [nonneg_of_mul_nonneg_right hnonneg (by positivity)]

lemma inv_sqrt_two_lt_kappa0 : 1 / Real.sqrt 2 < kappa0 := by
  rw [kappa0_def, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

lemma cyclicSum_one_one_eq (x : Fin 8 → ℝ) :
    cyclicSum 1 1 x = ∑ i : Fin 8, x i * x (cycNext i) := by simp [cyclicSum_def]

lemma mul_cyclicSum_le_sub_phi8 {x : Fin 8 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin 8, x i) * cyclicSum 1 1 x ≤ sumPow32_8 x ^ 2 - phi8 x := by
  have hS : 0 ≤ ∑ i : Fin 8, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hbound : cyclicSum 1 1 x ≤
      kappa0 * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) +
        sumEven8 x * sumOdd8 x / 2 := by
    rw [cyclicSum_one_one_eq]
    have hmul := mul_le_mul_of_nonneg_right inv_sqrt_two_lt_kappa0.le (sumSq8_sub_even_odd_nonneg x)
    linarith [lem_spectral x]
  have hrhs : sumPow32_8 x ^ 2 - phi8 x = (∑ i : Fin 8, x i) *
      (kappa0 * (sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4) +
        sumEven8 x * sumOdd8 x / 2) := by rw [phi8_def]; ring
  rw [hrhs]; exact mul_le_mul_of_nonneg_left hbound hS

/-- Nonnegativity of `phi8` on `[0, ∞)^8` implies `HoldsFor 1 1 8`. -/
theorem holdsFor_eight_of_phi8_nonneg
    (hphi : ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ phi8 x) : HoldsFor 1 1 8 := by
  rw [holdsFor_def]; intro x hx
  have hexp : exponentC 1 1 = (3 / 2 : ℝ) := by rw [exponentC_def]; norm_num
  rw [hexp, ← sumPow32_8_def]; linarith [mul_cyclicSum_le_sub_phi8 hx, hphi x hx]

/-- Transfer of the equality characterization from `phi8 x = 0` to the `n = 8` arrangement
inequality. -/
theorem eq_const_of_cyclicSum_one_one_eq_of_phi8
    (hnonneg : ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ phi8 x)
    (heq : ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) → phi8 x = 0 → ∀ i j : Fin 8, x i = x j) :
    ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i : Fin 8, x i) * cyclicSum 1 1 x = (∑ i : Fin 8, x i ^ exponentC 1 1) ^ 2 →
      ∀ i j : Fin 8, x i = x j := by
  intro x hx hsum_eq
  have hexp : exponentC 1 1 = (3 / 2 : ℝ) := by rw [exponentC_def]; norm_num
  rw [hexp, ← sumPow32_8_def] at hsum_eq
  have hle := mul_cyclicSum_le_sub_phi8 hx
  exact heq x hx (le_antisymm (by linarith) (hnonneg x hx))

/-! ### 3. Symmetries and Homogeneity of `phi8` -/

lemma phi8_eq_of_eq_sums {x y : Fin 8 → ℝ}
    (hE : sumEven8 y = sumEven8 x) (hO : sumOdd8 y = sumOdd8 x)
    (hQ : sumSq8 y = sumSq8 x) (hP : sumPow32_8 y = sumPow32_8 x) : phi8 y = phi8 x := by
  have hS : ∑ i : Fin 8, y i = ∑ i : Fin 8, x i := by
    rw [sum_fin8_eq_sumEven8_add_sumOdd8, sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO]
  rw [phi8_def, phi8_def, hE, hO, hQ, hP, hS]

private lemma sum_ite_mod_perm (σ : Equiv.Perm (Fin 8)) {a b : ℕ}
    (hσ : ∀ i : Fin 8, (σ i).val % 2 = a ↔ i.val % 2 = b) (x : Fin 8 → ℝ) :
    (∑ i : Fin 8, if i.val % 2 = b then (x ∘ σ) i else 0) =
      ∑ i : Fin 8, if i.val % 2 = a then x i else 0 := by
  have hcongr : (∑ i : Fin 8, if i.val % 2 = b then (x ∘ σ) i else 0) =
      ∑ i : Fin 8, if (σ i).val % 2 = a then x (σ i) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply, hσ i]
  rw [hcongr]; exact Equiv.sum_comp σ (fun i ↦ if i.val % 2 = a then x i else 0)

lemma phi8_comp_perm_parity (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 8, Even (σ i).val ↔ Even i.val) (x : Fin 8 → ℝ) : phi8 (x ∘ σ) = phi8 x := by
  have h0 : ∀ i : Fin 8, (σ i).val % 2 = 0 ↔ i.val % 2 = 0 := fun i ↦ by
    simpa [Nat.even_iff] using hσ i
  have h1 : ∀ i : Fin 8, (σ i).val % 2 = 1 ↔ i.val % 2 = 1 := fun i ↦ by have h := h0 i; omega
  refine phi8_eq_of_eq_sums ?_ ?_ ?_ ?_
  · rw [sumEven8_eq_sum_ite, sumEven8_eq_sum_ite]; exact sum_ite_mod_perm σ h0 x
  · rw [sumOdd8_eq_sum_ite, sumOdd8_eq_sum_ite]; exact sum_ite_mod_perm σ h1 x
  · exact Equiv.sum_comp σ (fun i ↦ x i ^ 2)
  · exact Equiv.sum_comp σ (fun i ↦ x i ^ (3 / 2 : ℝ))

lemma phi8_comp_perm_fix_odd (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 8, Odd i.val → σ i = i) (x : Fin 8 → ℝ) : phi8 (x ∘ σ) = phi8 x := by
  refine phi8_comp_perm_parity σ (fun i ↦ ⟨fun heven ↦ ?_, fun heven ↦ ?_⟩) x
  · by_contra hodd; rw [hσ i (Nat.not_even_iff_odd.mp hodd)] at heven; exact hodd heven
  · by_contra hodd
    rw [σ.injective (hσ (σ i) (Nat.not_even_iff_odd.mp hodd))] at hodd; exact hodd heven

lemma phi8_comp_perm_fix_even (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 8, Even i.val → σ i = i) (x : Fin 8 → ℝ) : phi8 (x ∘ σ) = phi8 x := by
  refine phi8_comp_perm_parity σ (fun i ↦ ⟨fun heven ↦ ?_, fun heven ↦ ?_⟩) x
  · rw [σ.injective (hσ (σ i) heven)] at heven; exact heven
  · rw [hσ i heven]; exact heven

lemma phi8_comp_perm_swap_parity (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 8, Even (σ i).val ↔ Odd i.val) (x : Fin 8 → ℝ) : phi8 (x ∘ σ) = phi8 x := by
  have h10 : ∀ i : Fin 8, (σ i).val % 2 = 1 ↔ i.val % 2 = 0 := fun i ↦ by
    have hi := (hσ i).symm; rw [Nat.even_iff, Nat.odd_iff] at hi; omega
  have h01 : ∀ i : Fin 8, (σ i).val % 2 = 0 ↔ i.val % 2 = 1 := fun i ↦ by
    have hi := (hσ i).symm; rw [Nat.even_iff, Nat.odd_iff] at hi; omega
  have hE : sumEven8 (x ∘ σ) = sumOdd8 x := by
    rw [sumEven8_eq_sum_ite, sumOdd8_eq_sum_ite]; exact sum_ite_mod_perm σ h10 x
  have hO : sumOdd8 (x ∘ σ) = sumEven8 x := by
    rw [sumOdd8_eq_sum_ite, sumEven8_eq_sum_ite]; exact sum_ite_mod_perm σ h01 x
  have hQ : sumSq8 (x ∘ σ) = sumSq8 x := Equiv.sum_comp σ (fun i ↦ x i ^ 2)
  have hP : sumPow32_8 (x ∘ σ) = sumPow32_8 x := Equiv.sum_comp σ (fun i ↦ x i ^ (3 / 2 : ℝ))
  have hS : ∑ i : Fin 8, (x ∘ σ) i = ∑ i : Fin 8, x i := by
    rw [sum_fin8_eq_sumEven8_add_sumOdd8, sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO, add_comm]
  rw [phi8_def, phi8_def, hE, hO, hQ, hP, hS]; ring

lemma phi8_comp_cycShiftPerm (x : Fin 8 → ℝ) : phi8 (x ∘ cycShiftPerm 8) = phi8 x := by
  refine phi8_comp_perm_swap_parity (cycShiftPerm 8) (fun i ↦ ?_) x
  simp only [cycShiftPerm_apply, cycNext_val, Nat.even_iff, Nat.odd_iff]; fin_cases i <;> decide

lemma phi8_comp_cycNext (x : Fin 8 → ℝ) : phi8 (fun i ↦ x (cycNext i)) = phi8 x :=
  phi8_comp_cycShiftPerm x

private lemma rpow_three_halves_of_neg {u : ℝ} (hu : u < 0) : u ^ (3 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hu, show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_two]
  norm_num

private lemma mul_rpow_three_halves {c u : ℝ} (hc : 0 ≤ c) :
    (c * u) ^ (3 / 2 : ℝ) = c ^ (3 / 2 : ℝ) * u ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases le_or_gt 0 u with hu | hu
    · exact Real.mul_rpow hc hu
    · rw [rpow_three_halves_of_neg (mul_neg_of_pos_of_neg hc_pos hu),
        rpow_three_halves_of_neg hu, mul_zero]

private lemma rpow_three_halves_sq {c : ℝ} (hc : 0 ≤ c) : (c ^ (3 / 2 : ℝ)) ^ 2 = c ^ 3 := by
  rw [← Real.rpow_natCast (c ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hc]
  rw [show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma phi8_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin 8 → ℝ) :
    phi8 (fun i ↦ c * x i) = c ^ 3 * phi8 x := by
  have hE : sumEven8 (fun i ↦ c * x i) = c * sumEven8 x := by rw [sumEven8_def, sumEven8_def]; ring
  have hO : sumOdd8 (fun i ↦ c * x i) = c * sumOdd8 x := by rw [sumOdd8_def, sumOdd8_def]; ring
  have hQ : sumSq8 (fun i ↦ c * x i) = c ^ 2 * sumSq8 x := by
    simp only [sumSq8_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hS : (∑ i : Fin 8, c * x i) = c * ∑ i : Fin 8, x i := (Finset.mul_sum _ _ _).symm
  have hP : sumPow32_8 (fun i ↦ c * x i) = c ^ (3 / 2 : ℝ) * sumPow32_8 x := by
    simp only [sumPow32_8_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_rpow_three_halves hc
  rw [phi8_def, phi8_def, hE, hO, hQ, hS, hP, mul_pow, rpow_three_halves_sq hc]; ring

lemma phi8_smul_sq {r : ℝ} (hr : 0 ≤ r) (x : Fin 8 → ℝ) :
    phi8 (fun i ↦ r ^ 2 * x i) = r ^ 6 * phi8 x := by
  calc phi8 (fun i ↦ r ^ 2 * x i)
      = phi8 (fun i ↦ r * (r * x i)) := by congr 1; ext i; ring
    _ = r ^ 3 * (r ^ 3 * phi8 x) := by rw [phi8_smul hr, phi8_smul hr]
    _ = r ^ 6 * phi8 x := by ring

/-! ### 4. Perturbation Lemmas and General `n`-Variable Reduction -/

private lemma rpow_three_halves_eq_sqrt_pow_three {u : ℝ} (hu : 0 ≤ u) :
    u ^ (3 / 2 : ℝ) = Real.sqrt u ^ 3 := by
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul hu, ← Real.sqrt_eq_rpow, Real.rpow_natCast]

private noncomputable def rem32 (u u0 : ℝ) : ℝ :=
  u ^ (3 / 2 : ℝ) - u0 ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * Real.sqrt u0 * (u - u0)

private lemma rem32_abs_le (u0 δ B : ℝ) (hu0 : 0 < u0)
    (hlo : -B ≤ δ) (hhi : δ ≤ B) (hBu : B ≤ u0 / 2) :
    0 ≤ rem32 (u0 + δ) u0 ∧ rem32 (u0 + δ) u0 ≤ (5 / (2 * Real.sqrt u0)) * B ^ 2 := by
  have hu : 0 ≤ u0 + δ := by linarith
  have hle : u0 + δ ≤ 4 * u0 := by linarith
  set s := Real.sqrt (u0 + δ); set s0 := Real.sqrt u0
  have hs : 0 ≤ s := Real.sqrt_nonneg _; have hs0 : 0 < s0 := Real.sqrt_pos.mpr hu0
  have hsu : s ^ 2 = u0 + δ := Real.sq_sqrt hu; have hsu0 : s0 ^ 2 = u0 := Real.sq_sqrt hu0.le
  have hr : rem32 (u0 + δ) u0 = (s - s0) ^ 2 * (s + s0 / 2) := by
    rw [rem32, rpow_three_halves_eq_sqrt_pow_three hu, rpow_three_halves_eq_sqrt_pow_three hu0.le]
    change s ^ 3 - s0 ^ 3 - (3 / 2 : ℝ) * s0 * (u0 + δ - u0) = (s - s0) ^ 2 * (s + s0 / 2)
    rw [← hsu, ← hsu0]; ring
  refine ⟨by rw [hr]; positivity, ?_⟩
  have hs_le : s ≤ 2 * s0 := by
    linarith [nonneg_of_mul_nonneg_left (by nlinarith : (2 * s0 - s) * (2 * s0 + s) ≥ 0)
      (by linarith : 0 < 2 * s0 + s)]
  have hid : δ ^ 2 = (s - s0) ^ 2 * (s + s0) ^ 2 := by
    rw [show δ = s ^ 2 - s0 ^ 2 by linarith]; ring
  have hdiff_sq : (s - s0) ^ 2 * s0 ^ 2 ≤ δ ^ 2 := by
    rw [hid]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hδB : δ ^ 2 ≤ B ^ 2 := by nlinarith
  have hmul : (2 * s0) * rem32 (u0 + δ) u0 ≤ 5 * B ^ 2 := by
    have h1 : (2 * s0) * rem32 (u0 + δ) u0 = (s - s0) ^ 2 * (2 * s0 * (s + s0 / 2)) := by
      rw [hr]; ring
    have h2 : (s - s0) ^ 2 * (2 * s0 * (s + s0 / 2)) ≤ (s - s0) ^ 2 * (5 * s0 ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

private lemma exists_root_ivt {g R : ℝ → ℝ} {α β k t C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : k = α / β) (ht : 0 < t)
    (hCt : C * t < (3 / 2 : ℝ) * α) (hg_cont : Continuous g)
    (hg_eq : ∀ η ∈ Set.Icc (-2 * k * t) 0, g η = -(3 / 2 : ℝ) * (α * t + β * η) + R η)
    (hR : ∀ η ∈ Set.Icc (-2 * k * t) 0, 0 ≤ R η ∧ R η ≤ C * t ^ 2) :
    ∃ η ∈ Set.Icc (-2 * k * t) 0, g η = 0 ∧ -(C * t ^ 2) ≤ -(3 / 2 : ℝ) * (α * t + β * η) := by
  have hk_pos : 0 < k := hk ▸ div_pos hα hβ
  have hlo : -2 * k * t ≤ 0 := by nlinarith
  have hg0 : g 0 < 0 := by
    have hCt2 : C * t ^ 2 < (3 / 2 : ℝ) * α * t := by
      simpa [sq, mul_assoc] using mul_lt_mul_of_pos_right hCt ht
    linarith [hg_eq 0 ⟨hlo, le_rfl⟩, (hR 0 ⟨hlo, le_rfl⟩).2]
  have hg_neg : 0 < g (-2 * k * t) := by
    have hbk : β * k = α := hk ▸ mul_div_cancel₀ α hβ.ne'
    have hlin : α * t + β * (-2 * k * t) = -(α * t) := by
      calc α * t + β * (-2 * k * t) = α * t - 2 * (β * k) * t := by ring
        _ = -(α * t) := by rw [hbk]; ring
    linarith [hg_eq (-2 * k * t) ⟨le_rfl, hlo⟩, (hR (-2 * k * t) ⟨le_rfl, hlo⟩).1, hlin,
      mul_pos hα ht]
  rcases intermediate_value_Icc' hlo hg_cont.continuousOn ⟨hg0.le, hg_neg.le⟩ with ⟨η, hη, hgη⟩
  exact ⟨η, hη, hgη, by linarith [hg_eq η hη, (hR η hη).2]⟩

private lemma perturb_three_pos_ordered {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ a' b' c' : ℝ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ a' + b' + c' = a + b + c ∧
      a' ^ (3 / 2 : ℝ) + b' ^ (3 / 2 : ℝ) + c' ^ (3 / 2 : ℝ) =
        a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ) ∧
      a ^ 2 + b ^ 2 + c ^ 2 < a' ^ 2 + b' ^ 2 + c' ^ 2 := by
  have hb : 0 < b := lt_trans ha hab; have hc : 0 < c := lt_trans hb hbc
  set sa := Real.sqrt a; set sb := Real.sqrt b; set sc := Real.sqrt c
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha; have hsb : 0 < sb := Real.sqrt_pos.mpr hb
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hsab : sa < sb := Real.sqrt_lt_sqrt ha.le hab
  have hsbc : sb < sc := Real.sqrt_lt_sqrt hb.le hbc
  set α := sc - sa; set β := sc - sb
  have hα : 0 < α := sub_pos.mpr (lt_trans hsab hsbc); have hβ : 0 < β := sub_pos.mpr hsbc
  set k := α / β; have hk : 0 < k := div_pos hα hβ
  set Δ₁ := (sc - sa) * (sb - sa); have hΔ₁ : 0 < Δ₁ := mul_pos hα (sub_pos.mpr hsab)
  set C := 5 / (2 * sa) + (5 / (2 * sb)) * (4 * k ^ 2) + (5 / (2 * sc)) * (1 + 2 * k) ^ 2
  have hC : 0 < C := by positivity
  set M := (4 / 3 : ℝ) * (sc + sb) * C; have hM : 0 < M := by positivity
  set t := min (min (a / 2) (b / (4 * k)))
    (min (c / (2 * (1 + 2 * k))) (min ((3 * α) / (4 * C)) (Δ₁ / M)))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht_a : t ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_b : t ≤ b / (4 * k) := (min_le_left _ _).trans (min_le_right _ _)
  have ht_c : t ≤ c / (2 * (1 + 2 * k)) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_al : t ≤ (3 * α) / (4 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_d : t ≤ Δ₁ / M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2kt : 2 * k * t ≤ b / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * k)).mp ht_b]
  have h12kt : (1 + 2 * k) * t ≤ c / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + 2 * k))).mp ht_c]
  have hCt : C * t < (3 / 2 : ℝ) * α := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).mp ht_al]
  have hMt : M * t < 2 * Δ₁ := by
    linarith [(le_div_iff₀ hM).mp ht_d]
  let g : ℝ → ℝ := fun η ↦ Real.sqrt (a + t) ^ 3 + Real.sqrt (b + η) ^ 3 +
    Real.sqrt (c - t - η) ^ 3 - (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ))
  let R : ℝ → ℝ := fun η ↦ rem32 (a + t) a + rem32 (b + η) b + rem32 (c - t - η) c
  have hpos_of : ∀ η ∈ Set.Icc (-2 * k * t) 0, 0 < a + t ∧ 0 < b + η ∧ 0 < c - t - η :=
    fun η ⟨hlo, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩
  have hg_eq : ∀ η ∈ Set.Icc (-2 * k * t) 0, g η = -(3 / 2 : ℝ) * (α * t + β * η) + R η := by
    intro η hη; obtain ⟨ha1, hb1, hc1⟩ := hpos_of η hη
    simp only [g, R, ← rpow_three_halves_eq_sqrt_pow_three ha1.le,
      ← rpow_three_halves_eq_sqrt_pow_three hb1.le,
      ← rpow_three_halves_eq_sqrt_pow_three hc1.le, rem32]
    change _ = -(3 / 2 : ℝ) * ((sc - sa) * t + (sc - sb) * η) + _; ring
  have hR : ∀ η ∈ Set.Icc (-2 * k * t) 0, 0 ≤ R η ∧ R η ≤ C * t ^ 2 := by
    intro η ⟨hlo, hhi⟩; have hkt : 0 ≤ k * t := by positivity
    have ha_r := rem32_abs_le a t t ha (by linarith) le_rfl (by linarith)
    have hb_r := rem32_abs_le b η (2 * k * t) hb (by linarith) (by linarith) h2kt
    have hc_r := rem32_abs_le c (-(t + η)) ((1 + 2 * k) * t) hc (by linarith) (by linarith) h12kt
    rw [show c + -(t + η) = c - t - η by ring] at hc_r
    have hCeq : (5 / (2 * sa)) * t ^ 2 + (5 / (2 * sb)) * (2 * k * t) ^ 2 +
        (5 / (2 * sc)) * ((1 + 2 * k) * t) ^ 2 = C * t ^ 2 := by simp only [C]; ring
    exact ⟨by change 0 ≤ _ + _ + _; linarith only [ha_r.1, hb_r.1, hc_r.1],
      by change rem32 (a + t) a + rem32 (b + η) b + rem32 (c - t - η) c ≤ _
         linarith only [ha_r.2, hb_r.2, hc_r.2, hCeq]⟩
  obtain ⟨η, hη, hgη, hL_ge⟩ := exists_root_ivt hα hβ rfl ht_pos hCt (by fun_prop) hg_eq hR
  obtain ⟨ha1, hb1, hc1⟩ := hpos_of η hη
  refine ⟨a + t, b + η, c - t - η, ha1, hb1, hc1, by ring, ?_, ?_⟩
  · simp only [g] at hgη
    rw [rpow_three_halves_eq_sqrt_pow_three ha1.le,
      rpow_three_halves_eq_sqrt_pow_three hb1.le,
      rpow_three_halves_eq_sqrt_pow_three hc1.le]
    linarith only [hgη]
  · have hquad : (a + t) ^ 2 + (b + η) ^ 2 + (c - t - η) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) =
        2 * Δ₁ * t + (4 / 3 : ℝ) * (sc + sb) * (-(3 / 2 : ℝ) * (α * t + β * η)) +
          ((t + η) ^ 2 + t ^ 2 + η ^ 2) := by
      change _ = 2 * ((sc - sa) * (sb - sa)) * t + (4 / 3 : ℝ) * (sc + sb) *
        (-(3 / 2 : ℝ) * ((sc - sa) * t + (sc - sb) * η)) + ((t + η) ^ 2 + t ^ 2 + η ^ 2)
      rw [← Real.sq_sqrt ha.le, ← Real.sq_sqrt hb.le, ← Real.sq_sqrt hc.le]; ring
    have hmul : -(M * t ^ 2) ≤ (4 / 3 : ℝ) * (sc + sb) * (-(3 / 2 : ℝ) * (α * t + β * η)) := by
      rw [show -(M * t ^ 2) = (4 / 3 : ℝ) * (sc + sb) * -(C * t ^ 2) by simp only [M]; ring]
      exact mul_le_mul_of_nonneg_left hL_ge (by positivity)
    have hsq_nonneg : 0 ≤ (t + η) ^ 2 + t ^ 2 + η ^ 2 := by positivity
    have hMt2 : M * t ^ 2 < 2 * Δ₁ * t := by
      simpa [sq, mul_assoc] using mul_lt_mul_of_pos_right hMt ht_pos
    linarith only [hquad, hmul, hsq_nonneg, hMt2]

private lemma perturb_three_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ a' b' c' : ℝ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ a' + b' + c' = a + b + c ∧
      a' ^ (3 / 2 : ℝ) + b' ^ (3 / 2 : ℝ) + c' ^ (3 / 2 : ℝ) =
        a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ) ∧
      a ^ 2 + b ^ 2 + c ^ 2 < a' ^ 2 + b' ^ 2 + c' ^ 2 := by
  have aux : ∀ {x y z : ℝ}, 0 < x → x < y → 0 < z → y ≠ z → x ≠ z →
      ∃ x' y' z' : ℝ, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧ x' + y' + z' = x + y + z ∧
        x' ^ (3 / 2 : ℝ) + y' ^ (3 / 2 : ℝ) + z' ^ (3 / 2 : ℝ) =
          x ^ (3 / 2 : ℝ) + y ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ) ∧
        x ^ 2 + y ^ 2 + z ^ 2 < x' ^ 2 + y' ^ 2 + z' ^ 2 := by
    intro x y z hx hxy hz hyz hxz
    rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact perturb_three_pos_ordered hx hxy h2
    · rcases lt_or_gt_of_ne hxz with h3 | h3
      · obtain ⟨x', z', y', hx', hz', hy', s, p, q⟩ := perturb_three_pos_ordered hx h3 h2
        exact ⟨x', y', z', hx', hy', hz', by linarith, by linarith, by linarith⟩
      · obtain ⟨z', x', y', hz', hx', hy', s, p, q⟩ := perturb_three_pos_ordered hz h3 hxy
        exact ⟨x', y', z', hx', hy', hz', by linarith, by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact aux ha h1 hc hbc hac
  · obtain ⟨b', a', c', hb', ha', hc', s, p, q⟩ := aux hb h1 hc hac hbc
    exact ⟨a', b', c', ha', hb', hc', by linarith, by linarith, by linarith⟩

private lemma perturb_fin_three {n : ℕ} (y : Fin n → ℝ) (hy : ∀ m, 0 ≤ y m)
    {i j k : Fin n} (hi : 0 < y i) (hj : 0 < y j) (hk : 0 < y k)
    (hij : y i ≠ y j) (hjk : y j ≠ y k) (hik : y i ≠ y k) :
    ∃ y' : Fin n → ℝ, (∀ m, 0 ≤ y' m) ∧ (∀ m, m ≠ i → m ≠ j → m ≠ k → y' m = y m) ∧
      (∑ m : Fin n, y' m = ∑ m : Fin n, y m) ∧
      (∑ m : Fin n, y' m ^ (3 / 2 : ℝ) = ∑ m : Fin n, y m ^ (3 / 2 : ℝ)) ∧
      (∑ m : Fin n, y m ^ 2 < ∑ m : Fin n, y' m ^ 2) := by
  have hne_ij : i ≠ j := fun h ↦ hij (congrArg y h)
  have hne_jk : j ≠ k := fun h ↦ hjk (congrArg y h)
  have hne_ik : i ≠ k := fun h ↦ hik (congrArg y h)
  obtain ⟨a', b', c', ha', hb', hc', hsum, hpow, hsq⟩ := perturb_three_pos hi hj hk hij hjk hik
  classical
  let y' : Fin n → ℝ := fun m ↦
    if m = i then a' else if m = j then b' else if m = k then c' else y m
  have hy'i : y' i = a' := by simp [y']
  have hy'j : y' j = b' := by simp [y', hne_ij.symm]
  have hy'k : y' k = c' := by simp [y', hne_ik.symm, hne_jk.symm]
  have hy'_out : ∀ m, m ≠ i → m ≠ j → m ≠ k → y' m = y m := fun m mi mj mk ↦ by
    simp [y', mi, mj, mk]
  have hy'_nonneg : ∀ m, 0 ≤ y' m := fun m ↦ by dsimp [y']; split_ifs <;> linarith [hy m]
  let S3 : Finset (Fin n) := {i, j, k}
  have hsum_diff : ∀ f : ℝ → ℝ, (∑ m : Fin n, f (y' m)) - (∑ m : Fin n, f (y m)) =
      (f a' - f (y i)) + (f b' - f (y j)) + (f c' - f (y k)) := by
    intro f; rw [← Finset.sum_sub_distrib]
    have hsub : (∑ m : Fin n, (f (y' m) - f (y m))) = ∑ m ∈ S3, (f (y' m) - f (y m)) := by
      refine (Finset.sum_subset (Finset.subset_univ S3) ?_).symm
      intro m _ hm; simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [hy'_out m hm.1 hm.2.1 hm.2.2, sub_self]
    rw [hsub]; simp only [S3]
    rw [Finset.sum_insert (by simp [hne_ij, hne_ik]), Finset.sum_insert (by simp [hne_jk]),
      Finset.sum_singleton, hy'i, hy'j, hy'k]; ring
  exact ⟨y', hy'_nonneg, hy'_out, by linarith [hsum_diff (fun u ↦ u)],
    by linarith [hsum_diff (fun u ↦ u ^ (3 / 2 : ℝ))], by linarith [hsum_diff (fun u ↦ u ^ 2)]⟩

private lemma isCompact_nonneg_sum_eq {n : ℕ} (S P : ℝ) :
    IsCompact {y : Fin n → ℝ |
      (∀ i, 0 ≤ y i) ∧ ∑ i : Fin n, y i = S ∧ ∑ i : Fin n, y i ^ (3 / 2 : ℝ) = P} := by
  let K : Set (Fin n → ℝ) :=
    {y | (∀ i, 0 ≤ y i) ∧ ∑ i : Fin n, y i = S ∧ ∑ i : Fin n, y i ^ (3 / 2 : ℝ) = P}
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) S
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : K ⊆ B := fun y hy i _ ↦ ⟨hy.1 i, by
    have hle := Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
    linarith [hy.2.1]⟩
  have hK_eq : K = (⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ici 0) ∩
      ({y : Fin n → ℝ | ∑ i : Fin n, y i = S} ∩
        {y : Fin n → ℝ | ∑ i : Fin n, Real.sqrt (y i) ^ 3 = P}) := by
    ext y
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hy0, hS, hP⟩ ↦ ⟨hy0, hS, hP ▸ Finset.sum_congr rfl fun i _ ↦
      (rpow_three_halves_eq_sqrt_pow_three (hy0 i)).symm⟩,
      fun ⟨hy0, hS, hP⟩ ↦ ⟨hy0, hS, hP ▸ Finset.sum_congr rfl fun i _ ↦
      rpow_three_halves_eq_sqrt_pow_three (hy0 i)⟩⟩
  have hclosed : IsClosed K := by
    rw [hK_eq]
    refine (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter ?_
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact hB.of_isClosed_subset hclosed hsub

private lemma at_most_two_of_no_three {n : ℕ} (y : Fin n → ℝ) (P : Fin n → Prop)
    (hno3 : ∀ i j k : Fin n, P i → P j → P k → 0 < y i → 0 < y j → 0 < y k →
      y i ≠ y j → y j ≠ y k → y i ≠ y k → False) :
    ∃ a b : ℝ, ∀ i : Fin n, P i → 0 < y i → y i = a ∨ y i = b := by
  classical
  by_cases h1 : ∃ i : Fin n, P i ∧ 0 < y i
  · rcases h1 with ⟨i1, hi1P, hi1pos⟩
    by_cases h2 : ∃ i : Fin n, P i ∧ 0 < y i ∧ y i ≠ y i1
    · rcases h2 with ⟨i2, hi2P, hi2pos, hne12⟩
      refine ⟨y i1, y i2, fun i hiP hipos ↦ ?_⟩
      by_contra hnot; push Not at hnot
      exact hno3 i1 i2 i hi1P hi2P hiP hi1pos hi2pos hipos hne12.symm hnot.2.symm hnot.1.symm
    · push Not at h2; exact ⟨y i1, y i1, fun i hiP hipos ↦ Or.inl (h2 i hiP hipos)⟩
  · push Not at h1; exact ⟨0, 0, fun i hiP hipos ↦ absurd hipos (not_lt.mpr (h1 i hiP))⟩

/-- Any nonnegative `n`-tuple maximizing `∑ y i ^ 2` among nonnegative tuples with the same
`∑ y i` and `∑ y i ^ (3 / 2 : ℝ)` takes at most two distinct positive values. -/
theorem at_most_two_pos_of_max_sumSq {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hmax : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      (∑ i : Fin n, z i = ∑ i : Fin n, y i) →
      (∑ i : Fin n, z i ^ (3 / 2 : ℝ) = ∑ i : Fin n, y i ^ (3 / 2 : ℝ)) →
      ∑ i : Fin n, z i ^ 2 ≤ ∑ i : Fin n, y i ^ 2) :
    ∃ a b : ℝ, ∀ i : Fin n, 0 < y i → y i = a ∨ y i = b := by
  obtain ⟨a, b, hab⟩ := at_most_two_of_no_three y (fun _ ↦ True)
      fun i j k _ _ _ hi hj hk hij hjk hik ↦ by
    obtain ⟨y', hy'0, _, hS, hP, hQ⟩ := perturb_fin_three y hy hi hj hk hij hjk hik
    linarith [hmax y' hy'0 hS hP]
  exact ⟨a, b, fun i hi ↦ hab i trivial hi⟩

/-- General `n`-variable Lagrange reduction: for any `x : Fin n → ℝ` with `x ≥ 0`, there exists
`y ≥ 0` with the same `∑ x i` and `∑ x i ^ (3 / 2 : ℝ)`, larger or equal `∑ x i ^ 2`, and at
most two distinct positive coordinate values. -/
theorem exists_at_most_two_pos_of_max_sumSq {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧
      (∑ i : Fin n, y i = ∑ i : Fin n, x i) ∧
      (∑ i : Fin n, y i ^ (3 / 2 : ℝ) = ∑ i : Fin n, x i ^ (3 / 2 : ℝ)) ∧
      (∑ i : Fin n, x i ^ 2 ≤ ∑ i : Fin n, y i ^ 2) ∧
      (∃ a b : ℝ, ∀ i : Fin n, 0 < y i → y i = a ∨ y i = b) := by
  let K : Set (Fin n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧
    ∑ i : Fin n, y i = ∑ i : Fin n, x i ∧
    ∑ i : Fin n, y i ^ (3 / 2 : ℝ) = ∑ i : Fin n, x i ^ (3 / 2 : ℝ)}
  have hK : IsCompact K := isCompact_nonneg_sum_eq _ _
  obtain ⟨y, hyK, hyMax⟩ := hK.exists_isMaxOn ⟨x, hx, rfl, rfl⟩ (by fun_prop :
    Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2)).continuousOn
  have hmax : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      (∑ i : Fin n, z i = ∑ i : Fin n, y i) →
      (∑ i : Fin n, z i ^ (3 / 2 : ℝ) = ∑ i : Fin n, y i ^ (3 / 2 : ℝ)) →
      ∑ i : Fin n, z i ^ 2 ≤ ∑ i : Fin n, y i ^ 2 :=
    fun z hz hS hP ↦ hyMax ⟨hz, hS.trans hyK.2.1, hP.trans hyK.2.2⟩
  refine ⟨y, hyK.1, hyK.2.1, hyK.2.2, hyMax ⟨hx, rfl, rfl⟩,
    at_most_two_pos_of_max_sumSq y hyK.1 hmax⟩

/-! ### 5. Four-Variable Perturbation and Property `(𝒞)` Reduction -/

private lemma perturb_four_pos_ordered {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hsqrt : Real.sqrt a + Real.sqrt b < Real.sqrt c + Real.sqrt d) :
    ∃ a' b' c' d' : ℝ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ 0 < d' ∧ a' + b' = a + b ∧ c' + d' = c + d ∧
      a' ^ (3 / 2 : ℝ) + b' ^ (3 / 2 : ℝ) + c' ^ (3 / 2 : ℝ) + d' ^ (3 / 2 : ℝ) =
        a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ) + d ^ (3 / 2 : ℝ) ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 := by
  have hb : 0 < b := lt_trans ha hab; have hd : 0 < d := lt_trans hc hcd
  set sa := Real.sqrt a; set sb := Real.sqrt b; set sc := Real.sqrt c; set sd := Real.sqrt d
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha; have hsb : 0 < sb := Real.sqrt_pos.mpr hb
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc; have hsd : 0 < sd := Real.sqrt_pos.mpr hd
  set α := sb - sa; set β := sd - sc; set Δ := (sc + sd) - (sa + sb)
  have hα : 0 < α := sub_pos.mpr (Real.sqrt_lt_sqrt ha.le hab)
  have hβ : 0 < β := sub_pos.mpr (Real.sqrt_lt_sqrt hc.le hcd)
  have hΔ : 0 < Δ := sub_pos.mpr hsqrt
  set k := α / β; have hk : 0 < k := div_pos hα hβ
  set C := 5 / (2 * sa) + 5 / (2 * sb) + (5 / (2 * sc) + 5 / (2 * sd)) * (4 * k ^ 2)
  have hC : 0 < C := by positivity
  set M := (4 / 3 : ℝ) * (sc + sd) * C; have hM : 0 < M := by positivity
  set t := min (min (a / 2) (b / 2))
    (min (min (c / (4 * k)) (d / (4 * k))) (min ((3 * α) / (4 * C)) ((α * Δ) / M)))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have ht_a : t ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_b : t ≤ b / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ht_c : t ≤ c / (4 * k) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_d : t ≤ d / (4 * k) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_al : t ≤ (3 * α) / (4 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_dl : t ≤ (α * Δ) / M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2kt_c : 2 * k * t ≤ c / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * k)).mp ht_c]
  have h2kt_d : 2 * k * t ≤ d / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * k)).mp ht_d]
  have hCt : C * t < (3 / 2 : ℝ) * α := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).mp ht_al]
  have hMt : M * t < 2 * (α * Δ) := by
    have h := (le_div_iff₀ hM).mp ht_dl
    linarith [mul_pos hα hΔ]
  let g : ℝ → ℝ := fun η ↦ Real.sqrt (a + t) ^ 3 + Real.sqrt (b - t) ^ 3 +
    Real.sqrt (c + η) ^ 3 + Real.sqrt (d - η) ^ 3 -
    (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ) + d ^ (3 / 2 : ℝ))
  let R : ℝ → ℝ := fun η ↦ rem32 (a + t) a + rem32 (b - t) b + rem32 (c + η) c + rem32 (d - η) d
  have hpos_of : ∀ η ∈ Set.Icc (-2 * k * t) 0,
      0 < a + t ∧ 0 < b - t ∧ 0 < c + η ∧ 0 < d - η := fun η ⟨hlo, _⟩ ↦
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hg_eq : ∀ η ∈ Set.Icc (-2 * k * t) 0, g η = -(3 / 2 : ℝ) * (α * t + β * η) + R η := by
    intro η hη; obtain ⟨ha1, hb1, hc1, hd1⟩ := hpos_of η hη
    simp only [g, R, ← rpow_three_halves_eq_sqrt_pow_three ha1.le,
      ← rpow_three_halves_eq_sqrt_pow_three hb1.le, ← rpow_three_halves_eq_sqrt_pow_three hc1.le,
      ← rpow_three_halves_eq_sqrt_pow_three hd1.le, rem32]
    change _ = -(3 / 2 : ℝ) * ((sb - sa) * t + (sd - sc) * η) + _; ring
  have hR : ∀ η ∈ Set.Icc (-2 * k * t) 0, 0 ≤ R η ∧ R η ≤ C * t ^ 2 := by
    intro η ⟨hlo, hhi⟩
    have ha_r := rem32_abs_le a t t ha (by linarith) le_rfl (by linarith)
    have hb_r := rem32_abs_le b (-t) t hb (by linarith) (by linarith) (by linarith)
    have hc_r := rem32_abs_le c η (2 * k * t) hc (by linarith) (by linarith) h2kt_c
    have hd_r := rem32_abs_le d (-η) (2 * k * t) hd (by linarith) (by linarith) h2kt_d
    rw [show b + -t = b - t by ring] at hb_r; rw [show d + -η = d - η by ring] at hd_r
    have hCeq : (5 / (2 * sa)) * t ^ 2 + (5 / (2 * sb)) * t ^ 2 +
        (5 / (2 * sc)) * (2 * k * t) ^ 2 + (5 / (2 * sd)) * (2 * k * t) ^ 2 = C * t ^ 2 := by
      simp only [C]; ring
    exact ⟨by change 0 ≤ _ + _ + _ + _; linarith only [ha_r.1, hb_r.1, hc_r.1, hd_r.1],
      by change rem32 (a + t) a + rem32 (b - t) b + rem32 (c + η) c + rem32 (d - η) d ≤ _
         linarith only [ha_r.2, hb_r.2, hc_r.2, hd_r.2, hCeq]⟩
  obtain ⟨η, hη, hgη, hL_ge⟩ := exists_root_ivt hα hβ rfl ht_pos hCt (by fun_prop) hg_eq hR
  obtain ⟨ha1, hb1, hc1, hd1⟩ := hpos_of η hη
  refine ⟨a + t, b - t, c + η, d - η, ha1, hb1, hc1, hd1, by ring, by ring, ?_, ?_⟩
  · simp only [g] at hgη
    rw [rpow_three_halves_eq_sqrt_pow_three ha1.le,
      rpow_three_halves_eq_sqrt_pow_three hb1.le,
      rpow_three_halves_eq_sqrt_pow_three hc1.le,
      rpow_three_halves_eq_sqrt_pow_three hd1.le]
    linarith only [hgη]
  · have hquad : (a + t) ^ 2 + (b - t) ^ 2 + (c + η) ^ 2 + (d - η) ^ 2 -
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
        2 * (α * Δ) * t + (4 / 3 : ℝ) * (sc + sd) * (-(3 / 2 : ℝ) * (α * t + β * η)) +
          (2 * t ^ 2 + 2 * η ^ 2) := by
      change _ = 2 * ((sb - sa) * (sc + sd - (sa + sb))) * t + (4 / 3 : ℝ) * (sc + sd) *
        (-(3 / 2 : ℝ) * ((sb - sa) * t + (sd - sc) * η)) + (2 * t ^ 2 + 2 * η ^ 2)
      rw [← Real.sq_sqrt ha.le, ← Real.sq_sqrt hb.le, ← Real.sq_sqrt hc.le, ← Real.sq_sqrt hd.le]
      ring
    have hmul : -(M * t ^ 2) ≤ (4 / 3 : ℝ) * (sc + sd) * (-(3 / 2 : ℝ) * (α * t + β * η)) := by
      rw [show -(M * t ^ 2) = (4 / 3 : ℝ) * (sc + sd) * -(C * t ^ 2) by simp only [M]; ring]
      exact mul_le_mul_of_nonneg_left hL_ge (by positivity)
    have hsq_nonneg : 0 ≤ 2 * t ^ 2 + 2 * η ^ 2 := by positivity
    have hMt2 : M * t ^ 2 < 2 * (α * Δ) * t := by
      simpa [sq, mul_assoc] using mul_lt_mul_of_pos_right hMt ht_pos
    linarith only [hquad, hmul, hsq_nonneg, hMt2]

private lemma perturb_four_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : Real.sqrt a + Real.sqrt b ≠ Real.sqrt c + Real.sqrt d) :
    ∃ a' b' c' d' : ℝ,
      0 < a' ∧ 0 < b' ∧ 0 < c' ∧ 0 < d' ∧ a' + b' = a + b ∧ c' + d' = c + d ∧
      a' ^ (3 / 2 : ℝ) + b' ^ (3 / 2 : ℝ) + c' ^ (3 / 2 : ℝ) + d' ^ (3 / 2 : ℝ) =
        a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ) + d ^ (3 / 2 : ℝ) ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 := by
  have aux : ∀ {u v w z : ℝ}, 0 < u → u < v → 0 < w → w < z →
      Real.sqrt u + Real.sqrt v ≠ Real.sqrt w + Real.sqrt z →
      ∃ u' v' w' z' : ℝ, 0 < u' ∧ 0 < v' ∧ 0 < w' ∧ 0 < z' ∧ u' + v' = u + v ∧ w' + z' = w + z ∧
        u' ^ (3 / 2 : ℝ) + v' ^ (3 / 2 : ℝ) + w' ^ (3 / 2 : ℝ) + z' ^ (3 / 2 : ℝ) =
          u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ) + w ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ) ∧
        u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2 < u' ^ 2 + v' ^ 2 + w' ^ 2 + z' ^ 2 := by
    intro u v w z hu huv hw hwz h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact perturb_four_pos_ordered hu huv hw hwz hlt
    · obtain ⟨w', z', u', v', hw', hz', hu', hv', hs1, hs2, hp, hq⟩ :=
        perturb_four_pos_ordered hw hwz hu huv hgt
      exact ⟨u', v', w', z', hu', hv', hw', hz', hs2, hs1, by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · exact aux ha h1 hc h2 hne
  · obtain ⟨a', b', d', c', ha', hb', hd', hc', hs1, hs2, hp, hq⟩ :=
      aux ha h1 hd h2 (by simpa [add_comm] using hne)
    exact ⟨a', b', c', d', ha', hb', hc', hd', hs1, by linarith, by linarith, by linarith⟩
  · obtain ⟨b', a', c', d', hb', ha', hc', hd', hs1, hs2, hp, hq⟩ :=
      aux hb h1 hc h2 (by simpa [add_comm] using hne)
    exact ⟨a', b', c', d', ha', hb', hc', hd', by linarith, hs2, by linarith, by linarith⟩
  · obtain ⟨b', a', d', c', hb', ha', hd', hc', hs1, hs2, hp, hq⟩ :=
      aux hb h1 hd h2 (by simpa [add_comm] using hne)
    exact ⟨a', b', c', d', ha', hb', hc', hd', by linarith, by linarith, by linarith, by linarith⟩

/-- Property `(𝒞)` constraining the positive entries within each parity class of `Fin 8 → ℝ`:
at most two distinct positive values per parity class, with equal square-root sums whenever
both classes achieve two distinct positive values. -/
def SatisfiesPropertyC (y : Fin 8 → ℝ) : Prop :=
  (∃ a b : ℝ, ∀ i : Fin 8, Even i.val → 0 < y i → y i = a ∨ y i = b) ∧
  (∃ c d : ℝ, ∀ i : Fin 8, Odd i.val → 0 < y i → y i = c ∨ y i = d) ∧
  (∀ a b c d : ℝ, a ≠ b → c ≠ d →
    (∃ i, Even i.val ∧ 0 < y i ∧ y i = a) →
    (∃ i, Even i.val ∧ 0 < y i ∧ y i = b) →
    (∃ j, Odd j.val ∧ 0 < y j ∧ y j = c) →
    (∃ j, Odd j.val ∧ 0 < y j ∧ y j = d) →
    Real.sqrt a + Real.sqrt b = Real.sqrt c + Real.sqrt d)

lemma satisfiesPropertyC_def (y : Fin 8 → ℝ) :
    SatisfiesPropertyC y ↔
      (∃ a b : ℝ, ∀ i : Fin 8, Even i.val → 0 < y i → y i = a ∨ y i = b) ∧
      (∃ c d : ℝ, ∀ i : Fin 8, Odd i.val → 0 < y i → y i = c ∨ y i = d) ∧
      (∀ a b c d : ℝ, a ≠ b → c ≠ d →
        (∃ i, Even i.val ∧ 0 < y i ∧ y i = a) →
        (∃ i, Even i.val ∧ 0 < y i ∧ y i = b) →
        (∃ j, Odd j.val ∧ 0 < y j ∧ y j = c) →
        (∃ j, Odd j.val ∧ 0 < y j ∧ y j = d) →
        Real.sqrt a + Real.sqrt b = Real.sqrt c + Real.sqrt d) := Iff.rfl

private lemma exists_max_sumSq8 (x : Fin 8 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : Fin 8 → ℝ, (∀ i, 0 ≤ y i) ∧
      sumEven8 y = sumEven8 x ∧ sumOdd8 y = sumOdd8 x ∧ sumPow32_8 y = sumPow32_8 x ∧
      sumSq8 x ≤ sumSq8 y ∧ (∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        sumEven8 z = sumEven8 y → sumOdd8 z = sumOdd8 y → sumPow32_8 z = sumPow32_8 y →
        sumSq8 z ≤ sumSq8 y) := by
  let K : Set (Fin 8 → ℝ) := {y | (∀ i, 0 ≤ y i) ∧
    sumEven8 y = sumEven8 x ∧ sumOdd8 y = sumOdd8 x ∧ sumPow32_8 y = sumPow32_8 x}
  let K0 : Set (Fin 8 → ℝ) := {y | (∀ i, 0 ≤ y i) ∧
    ∑ i : Fin 8, y i = ∑ i : Fin 8, x i ∧ ∑ i : Fin 8, y i ^ (3 / 2 : ℝ) = sumPow32_8 x}
  have hK_eq : K = K0 ∩ ({y | sumEven8 y = sumEven8 x} ∩ {y | sumOdd8 y = sumOdd8 x}) := by
    ext y; simp only [K, K0, Set.mem_inter_iff, Set.mem_ofPred_eq, sumPow32_8_def]
    refine ⟨fun ⟨hy0, hE, hO, hP⟩ ↦ ⟨⟨hy0, ?_, hP⟩, hE, hO⟩, fun ⟨⟨hy0, _, hP⟩, hE, hO⟩ ↦
      ⟨hy0, hE, hO, hP⟩⟩
    rw [sum_fin8_eq_sumEven8_add_sumOdd8, sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO]
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    refine (isCompact_nonneg_sum_eq _ _).inter_right
      ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const))
    · simp only [show sumEven8 = fun y : Fin 8 → ℝ ↦ y 0 + y 2 + y 4 + y 6 from
        funext sumEven8_def]; fun_prop
    · simp only [show sumOdd8 = fun y : Fin 8 → ℝ ↦ y 1 + y 3 + y 5 + y 7 from
        funext sumOdd8_def]; fun_prop
  have hQ_cont : Continuous sumSq8 := by
    simp only [show sumSq8 = fun y : Fin 8 → ℝ ↦ ∑ i : Fin 8, y i ^ 2 from funext sumSq8_def]
    fun_prop
  obtain ⟨y, hyK, hyMax⟩ := hK_compact.exists_isMaxOn ⟨x, hx, rfl, rfl, rfl⟩ hQ_cont.continuousOn
  exact ⟨y, hyK.1, hyK.2.1, hyK.2.2.1, hyK.2.2.2, hyMax ⟨hx, rfl, rfl, rfl⟩,
    fun z hz hE hO hP ↦ hyMax ⟨hz, hE.trans hyK.2.1, hO.trans hyK.2.2.1, hP.trans hyK.2.2.2⟩⟩

private lemma no_three_mod2 (y : Fin 8 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hmax : ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
      sumEven8 z = sumEven8 y → sumOdd8 z = sumOdd8 y → sumPow32_8 z = sumPow32_8 y →
      sumSq8 z ≤ sumSq8 y) (p : ℕ) (hp : p = 0 ∨ p = 1) :
    ∃ a b : ℝ, ∀ i : Fin 8, i.val % 2 = p → 0 < y i → y i = a ∨ y i = b := by
  refine at_most_two_of_no_three y (fun i : Fin 8 ↦ i.val % 2 = p) ?_
  intro i j k hiP hjP hkP hi hj hk hij hjk hik
  obtain ⟨y', hy'0, hy'_out, hS, hP, hQ⟩ := perturb_fin_three y hy hi hj hk hij hjk hik
  have hother : ∀ m : Fin 8, m.val % 2 ≠ p → y' m = y m := fun m hm ↦
    hy'_out m (fun h ↦ hm (h ▸ hiP)) (fun h ↦ hm (h ▸ hjP)) (fun h ↦ hm (h ▸ hkP))
  have hEO : sumEven8 y' = sumEven8 y ∧ sumOdd8 y' = sumOdd8 y := by
    rcases hp with rfl | rfl
    · have hO : sumOdd8 y' = sumOdd8 y := by
        rw [sumOdd8_eq_sum_ite, sumOdd8_eq_sum_ite]
        exact Finset.sum_congr rfl fun m _ ↦ by
          split_ifs with hm <;> [exact hother m (by omega); rfl]
      exact ⟨by linarith [sum_fin8_eq_sumEven8_add_sumOdd8 y', sum_fin8_eq_sumEven8_add_sumOdd8 y],
        hO⟩
    · have hE : sumEven8 y' = sumEven8 y := by
        rw [sumEven8_eq_sum_ite, sumEven8_eq_sum_ite]
        exact Finset.sum_congr rfl fun m _ ↦ by
          split_ifs with hm <;> [exact hother m (by omega); rfl]
      exact ⟨hE, by linarith [sum_fin8_eq_sumEven8_add_sumOdd8 y',
        sum_fin8_eq_sumEven8_add_sumOdd8 y]⟩
  have hle := hmax y' hy'0 hEO.1 hEO.2 hP; rw [sumSq8_def, sumSq8_def] at hle; linarith

private lemma satisfiesPropertyC_of_max_sumSq8 (y : Fin 8 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hmax : ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
      sumEven8 z = sumEven8 y → sumOdd8 z = sumOdd8 y → sumPow32_8 z = sumPow32_8 y →
      sumSq8 z ≤ sumSq8 y) : SatisfiesPropertyC y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.even_iff] using no_three_mod2 y hy hmax 0 (Or.inl rfl)
  · simpa only [Nat.odd_iff] using no_three_mod2 y hy hmax 1 (Or.inr rfl)
  · intro a b c d hab hcd ⟨i1, hi1E, hi1pos, hi1eq⟩ ⟨i2, hi2E, hi2pos, hi2eq⟩
      ⟨j1, hj1O, hj1pos, hj1eq⟩ ⟨j2, hj2O, hj2pos, hj2eq⟩
    by_contra hne
    obtain ⟨a', b', c', d', ha', hb', hc', hd', hE_s, hO_s, hP_s, hQ_s⟩ := perturb_four_pos
      (hi1eq ▸ hi1pos) (hi2eq ▸ hi2pos) (hj1eq ▸ hj1pos) (hj2eq ▸ hj2pos) hab hcd hne
    have hi12 : i1 ≠ i2 := fun h ↦ hab (by rw [← hi1eq, ← hi2eq, h])
    have hj12 : j1 ≠ j2 := fun h ↦ hcd (by rw [← hj1eq, ← hj2eq, h])
    have hi1j1 : i1 ≠ j1 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hj1O) hi1E
    have hi1j2 : i1 ≠ j2 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hj2O) hi1E
    have hi2j1 : i2 ≠ j1 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hj1O) hi2E
    have hi2j2 : i2 ≠ j2 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hj2O) hi2E
    classical
    let y' : Fin 8 → ℝ := fun m ↦ if m = i1 then a' else if m = i2 then b' else
      if m = j1 then c' else if m = j2 then d' else y m
    have hy'i1 : y' i1 = a' := by simp [y']
    have hy'i2 : y' i2 = b' := by simp [y', hi12.symm]
    have hy'j1 : y' j1 = c' := by simp [y', hi1j1.symm, hi2j1.symm]
    have hy'j2 : y' j2 = d' := by simp [y', hi1j2.symm, hi2j2.symm, hj12.symm]
    have hy'_out : ∀ m, m ≠ i1 → m ≠ i2 → m ≠ j1 → m ≠ j2 → y' m = y m :=
      fun m m1 m2 m3 m4 ↦ by simp [y', m1, m2, m3, m4]
    have hy'0 : ∀ m, 0 ≤ y' m := fun m ↦ by dsimp [y']; split_ifs <;> linarith [hy m]
    let S4 : Finset (Fin 8) := {i1, i2, j1, j2}
    have hdiff4 : ∀ f : Fin 8 → ℝ → ℝ, (∑ m : Fin 8, f m (y' m)) - (∑ m : Fin 8, f m (y m)) =
        (f i1 a' - f i1 a) + (f i2 b' - f i2 b) + (f j1 c' - f j1 c) + (f j2 d' - f j2 d) := by
      intro f; rw [← Finset.sum_sub_distrib]
      have hsub : (∑ m : Fin 8, (f m (y' m) - f m (y m))) = ∑ m ∈ S4, (f m (y' m) - f m (y m)) := by
        refine (Finset.sum_subset (Finset.subset_univ S4) ?_).symm
        intro m _ hm; simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [hy'_out m hm.1 hm.2.1 hm.2.2.1 hm.2.2.2, sub_self]
      rw [hsub]; simp only [S4]
      rw [Finset.sum_insert (by simp [hi12, hi1j1, hi1j2]),
        Finset.sum_insert (by simp [hi2j1, hi2j2]), Finset.sum_insert (by simp [hj12]),
        Finset.sum_singleton, hy'i1, hy'i2, hy'j1, hy'j2, hi1eq, hi2eq, hj1eq, hj2eq]; ring
    have hE : sumEven8 y' = sumEven8 y := by
      have h := hdiff4 (fun m u ↦ if m.val % 2 = 0 then u else 0)
      rw [← sumEven8_eq_sum_ite, ← sumEven8_eq_sum_ite] at h
      have hi1m : i1.val % 2 = 0 := Nat.even_iff.mp hi1E
      have hi2m : i2.val % 2 = 0 := Nat.even_iff.mp hi2E
      have hj1m : j1.val % 2 ≠ 0 := by have := Nat.odd_iff.mp hj1O; omega
      have hj2m : j2.val % 2 ≠ 0 := by have := Nat.odd_iff.mp hj2O; omega
      simp only [hi1m, hi2m, hj1m, hj2m, ↓reduceIte] at h; linarith
    have hO : sumOdd8 y' = sumOdd8 y := by
      have h := hdiff4 (fun m u ↦ if m.val % 2 = 1 then u else 0)
      rw [← sumOdd8_eq_sum_ite, ← sumOdd8_eq_sum_ite] at h
      have hj1m : j1.val % 2 = 1 := Nat.odd_iff.mp hj1O
      have hj2m : j2.val % 2 = 1 := Nat.odd_iff.mp hj2O
      have hi1m : i1.val % 2 ≠ 1 := by have := Nat.even_iff.mp hi1E; omega
      have hi2m : i2.val % 2 ≠ 1 := by have := Nat.even_iff.mp hi2E; omega
      simp only [hi1m, hi2m, hj1m, hj2m, ↓reduceIte] at h; linarith
    have hP : sumPow32_8 y' = sumPow32_8 y := by
      have h := hdiff4 (fun _ u ↦ u ^ (3 / 2 : ℝ)); simp only [sumPow32_8_def] at h ⊢; linarith
    have hQ : sumSq8 y < sumSq8 y' := by
      have h := hdiff4 (fun _ u ↦ u ^ 2); simp only [sumSq8_def] at h ⊢; linarith
    linarith [hmax y' hy'0 hE hO hP]

private lemma phi8_sub_of_eq_sums {x y : Fin 8 → ℝ}
    (hE : sumEven8 y = sumEven8 x) (hO : sumOdd8 y = sumOdd8 x) (hP : sumPow32_8 y = sumPow32_8 x) :
    phi8 x - phi8 y = (∑ i : Fin 8, x i) * kappa0 * (sumSq8 y - sumSq8 x) := by
  have hS : ∑ i : Fin 8, y i = ∑ i : Fin 8, x i := by
    rw [sum_fin8_eq_sumEven8_add_sumOdd8, sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO]
  rw [phi8_def, phi8_def, hE, hO, hP, hS]; ring

/-- Nonnegativity reduction for `phi8`: checking `0 ≤ phi8 y` on nonnegative vectors
satisfying `SatisfiesPropertyC y` implies `0 ≤ phi8 x` for all `x ∈ [0, ∞)^8`. -/
theorem lem_lagrange_nonneg
    (hC : ∀ y : Fin 8 → ℝ, (∀ i, 0 ≤ y i) → SatisfiesPropertyC y → 0 ≤ phi8 y) :
    ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ phi8 x := by
  intro x hx
  obtain ⟨y, hy0, hE, hO, hP, hQ_ge, hmax⟩ := exists_max_sumSq8 x hx
  have hphi_y := hC y hy0 (satisfiesPropertyC_of_max_sumSq8 y hy0 hmax)
  have hS_nonneg : 0 ≤ ∑ i : Fin 8, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hkap_nonneg : 0 ≤ kappa0 := by rw [kappa0_def]; norm_num
  have hnonneg_diff : 0 ≤ phi8 x - phi8 y := by
    rw [phi8_sub_of_eq_sums hE hO hP]; positivity
  linarith

/-- Equality-case reduction for `phi8`: if `0 ≤ phi8 y` and `phi8 y = 0` forces `y` to be
constant for `y` satisfying `SatisfiesPropertyC y`, then the same holds for all `x ∈ [0, ∞)^8`.
-/
theorem lem_lagrange_eq
    (hC : ∀ y : Fin 8 → ℝ, (∀ i, 0 ≤ y i) → SatisfiesPropertyC y → 0 ≤ phi8 y)
    (heqC : ∀ y : Fin 8 → ℝ, (∀ i, 0 ≤ y i) → SatisfiesPropertyC y →
      phi8 y = 0 → ∀ i j : Fin 8, y i = y j) :
    ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) → phi8 x = 0 → ∀ i j : Fin 8, x i = x j := by
  intro x hx hphix
  obtain ⟨y, hy0, hE, hO, hP, hQ_ge, hmax⟩ := exists_max_sumSq8 x hx
  have hyC := satisfiesPropertyC_of_max_sumSq8 y hy0 hmax
  have hphi_y_nonneg := hC y hy0 hyC
  have hS_nonneg : 0 ≤ ∑ i : Fin 8, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hkap_nonneg : 0 ≤ kappa0 := by rw [kappa0_def]; norm_num
  have hnonneg_diff : 0 ≤ phi8 x - phi8 y := by
    rw [phi8_sub_of_eq_sums hE hO hP]; positivity
  have hy_const := heqC y hy0 hyC (by linarith)
  set c := y 0; have hy_val : ∀ i : Fin 8, y i = c := fun i ↦ hy_const i 0
  have hEx : sumEven8 x = 4 * c := by
    rw [← hE, sumEven8_def, hy_val 0, hy_val 2, hy_val 4, hy_val 6]; ring
  have hOx : sumOdd8 x = 4 * c := by
    rw [← hO, sumOdd8_def, hy_val 1, hy_val 3, hy_val 5, hy_val 7]; ring
  have hQy : sumSq8 y = 8 * c ^ 2 := by
    rw [sumSq8_def, Fin.sum_univ_eight, hy_val 0, hy_val 1, hy_val 2, hy_val 3,
      hy_val 4, hy_val 5, hy_val 6, hy_val 7]; ring
  have hQx_le : sumSq8 x - (sumEven8 x ^ 2 + sumOdd8 x ^ 2) / 4 ≤ 0 := by rw [hEx, hOx]; linarith
  obtain ⟨⟨h02, h04, h06⟩, ⟨h13, h15, h17⟩⟩ := even_odd_const_of_sumSq8_sub_le_zero hQx_le
  have h01 : x 0 = x 1 := by
    have hE4 : sumEven8 x = 4 * x 0 := by rw [sumEven8_def]; linarith
    have hO4 : sumOdd8 x = 4 * x 1 := by rw [sumOdd8_def]; linarith
    linarith
  have hconst : ∀ k : Fin 8, x k = x 0 := fun k ↦ by
    fin_cases k <;> first
      | rfl | exact h01.symm | exact h02.symm | exact h04.symm | exact h06.symm
      | exact (h01.trans h13).symm | exact (h01.trans h15).symm | exact (h01.trans h17).symm
  intro i j; rw [hconst i, hconst j]

end Papers.arxiv_2610_33653
