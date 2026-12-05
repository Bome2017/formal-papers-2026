module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zamina E. Guliyeva, Narmin N. Aliyeva,
   Yagub N. Aliyev, "Optimal bounds for the ratio of differences of quadratic, arithmetic, and
   harmonic means", arXiv:2607.24123, https://arxiv.org/abs/2607.24123. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Real.Radon
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Means and Diagonal Limit

This module defines the harmonic mean `H_n`, arithmetic mean `A_n`, quadratic mean `Q_n`,
general real-exponent power mean `P_α`, and the mean difference ratio `(A_n - H_n) / (Q_n - H_n)`
for `n`-tuples of real numbers `x : Fin n → ℝ`, establishes their algebraic and topological
properties as well as the strict inequality chain `H_n < A_n < Q_n` on non-constant nonnegative
tuples, and proves that the mean difference ratio converges to `2 / 3` along non-constant tuples
approaching a positive constant diagonal `(x, …, x)` for `n ≥ 2`. All results are proved under
standard Lean axioms.

## Main declarations

* `harmonicMean`, `arithmeticMean`, `quadraticMean`, `powerMean`, `meanDiffRatio`: definitions of
  the harmonic, arithmetic, quadratic, and power means together with the mean difference ratio,
  accompanied by unfolding lemmas `*_def`.
* `harmonicMean_of_forall_pos`, `harmonicMean_of_exists_zero`, `harmonicMean_nonneg`,
  `harmonicMean_pos`, `harmonicMean_const`, `harmonicMean_smul`, `harmonicMean_comp_equiv`:
  evaluation, positivity, homogeneity, and permutation invariance for `harmonicMean`.
* `arithmeticMean_nonneg`, `arithmeticMean_pos`, `arithmeticMean_const`, `arithmeticMean_smul`,
  `arithmeticMean_comp_equiv`, `continuous_arithmeticMean`: algebraic and continuity API for
  `arithmeticMean`.
* `quadraticMean_nonneg`, `sq_quadraticMean`, `quadraticMean_pos`, `quadraticMean_const`,
  `quadraticMean_smul`, `quadraticMean_comp_equiv`, `continuous_quadraticMean`: algebraic,
  square, and continuity API for `quadraticMean`.
* `powerMean_one_eq_arithmeticMean`, `powerMean_two_eq_quadraticMean`,
  `powerMean_neg_one_eq_harmonicMean`, `powerMean_smul`: specialization of `powerMean` at exponents
  `1`, `2`, and `-1`, and positive homogeneity.
* `harmonicMean_le_arithmeticMean`, `harmonicMean_lt_arithmeticMean_of_ne`,
  `arithmeticMean_le_quadraticMean`, `arithmeticMean_lt_quadraticMean_of_ne`,
  `harmonicMean_lt_quadraticMean_of_ne`: weak and strict HM–AM–QM inequalities.
* `meanDiffRatio_smul`, `meanDiffRatio_comp_equiv`, `meanDiffRatio_mem_Ioo_of_ne`: scale and
  permutation invariance and open-interval confinement `(0, 1)` of `meanDiffRatio` on non-constant
  nonnegative tuples.
* `tendsto_meanDiffRatio_const`: diagonal limit `(A_n - H_n) / (Q_n - H_n) → 2 / 3` as
  `(x_1, …, x_n) → (x, …, x)` with `x > 0` and `n ≥ 2` along non-constant tuples.

## Source correspondence

* `sn-article.tex`:
  * Section 1 (`\label{sec1}`, equation on p. 2): `harmonicMean`, `arithmeticMean`,
    `quadraticMean`, `meanDiffRatio`
  * Section 2, Lemma 2.1 (Eq. (2.1)): `tendsto_meanDiffRatio_const`
  * Section 3, Remark 1: `powerMean`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_24123

/-! ### Definitions of means and the mean difference ratio -/

/-- The harmonic mean `H_n` of `x : Fin n → ℝ`, equal to `n / ∑ i, (x i)⁻¹` when every entry is
strictly positive and `0` otherwise (implementing the convention `H_n = 0` whenever any nonnegative
entry vanishes). -/
noncomputable def harmonicMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if ∀ i, 0 < x i then (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ else 0

/-- The arithmetic mean `A_n` of `x : Fin n → ℝ`, defined as `(∑ i, x i) / n`. -/
noncomputable def arithmeticMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / n

/-- The quadratic mean (root mean square) `Q_n` of `x : Fin n → ℝ`, defined as
`√((∑ i, x i ^ 2) / n)`. -/
noncomputable def quadraticMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, x i ^ 2) / n)

/-- The power mean `P_α` of order `α : ℝ` of `x : Fin n → ℝ`, defined as
`((∑ i, x i ^ α) / n) ^ (1 / α)`. -/
noncomputable def powerMean {n : ℕ} (α : ℝ) (x : Fin n → ℝ) : ℝ :=
  ((∑ i : Fin n, x i ^ α) / n) ^ (1 / α)

/-- The mean difference ratio `(A_n - H_n) / (Q_n - H_n)` of `x : Fin n → ℝ`. -/
noncomputable def meanDiffRatio {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (arithmeticMean x - harmonicMean x) / (quadraticMean x - harmonicMean x)

/-- Unfolding lemma for `harmonicMean`. -/
theorem harmonicMean_def {n : ℕ} (x : Fin n → ℝ) :
    harmonicMean x = if ∀ i, 0 < x i then (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ else 0 :=
  rfl

/-- Unfolding lemma for `arithmeticMean`. -/
theorem arithmeticMean_def {n : ℕ} (x : Fin n → ℝ) :
    arithmeticMean x = (∑ i : Fin n, x i) / n :=
  rfl

/-- Unfolding lemma for `quadraticMean`. -/
theorem quadraticMean_def {n : ℕ} (x : Fin n → ℝ) :
    quadraticMean x = Real.sqrt ((∑ i : Fin n, x i ^ 2) / n) :=
  rfl

/-- Unfolding lemma for `powerMean`. -/
theorem powerMean_def {n : ℕ} (α : ℝ) (x : Fin n → ℝ) :
    powerMean α x = ((∑ i : Fin n, x i ^ α) / n) ^ (1 / α) :=
  rfl

/-- Unfolding lemma for `meanDiffRatio`. -/
theorem meanDiffRatio_def {n : ℕ} (x : Fin n → ℝ) :
    meanDiffRatio x = (arithmeticMean x - harmonicMean x) / (quadraticMean x - harmonicMean x) :=
  rfl

/-! ### Harmonic mean API -/

/-- When every entry of `x` is strictly positive, `harmonicMean x = n / ∑ i, (x i)⁻¹`. -/
@[simp]
theorem harmonicMean_of_forall_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    harmonicMean x = (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ := by
  rw [harmonicMean_def]
  split_ifs
  rfl

/-- When at least one entry of `x` vanishes, `harmonicMean x = 0`. -/
@[simp]
theorem harmonicMean_of_exists_zero {n : ℕ} {x : Fin n → ℝ} (hx : ∃ i, x i = 0) :
    harmonicMean x = 0 := by
  rw [harmonicMean_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := hx
    exact absurd hi (h i).ne'
  · rfl

/-- The harmonic mean of any tuple of real numbers is nonnegative. -/
theorem harmonicMean_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ harmonicMean x := by
  rw [harmonicMean_def]
  split_ifs with h
  · exact div_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (h i).le)
  · exact le_rfl

/-- For `0 < n` and strictly positive entries, `harmonicMean x` is strictly positive. -/
theorem harmonicMean_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < harmonicMean x := by
  rw [harmonicMean_of_forall_pos hx]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  exact div_pos (Nat.cast_pos.mpr hn) (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) hne)

/-- For `0 < n` and `0 ≤ c`, the harmonic mean of the constant tuple `c` equals `c`. -/
@[simp]
theorem harmonicMean_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    harmonicMean (fun _ : Fin n ↦ c) = c := by
  rcases hc.eq_or_lt with rfl | hc'
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hn
    exact harmonicMean_of_exists_zero ⟨i₀, rfl⟩
  · rw [harmonicMean_of_forall_pos fun _ ↦ hc', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_mul_eq_div_div, div_self (Nat.cast_pos.mpr hn).ne',
      one_div, inv_inv]

/-- Positive homogeneity of `harmonicMean` for `0 ≤ c`. -/
theorem harmonicMean_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    harmonicMean (fun i ↦ c * x i) = c * harmonicMean x := by
  rcases hc.eq_or_lt with rfl | hc'
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hn
      rw [harmonicMean_of_exists_zero ⟨i₀, zero_mul _⟩, zero_mul]
  · have hiff : (∀ i, 0 < c * x i) ↔ (∀ i, 0 < x i) :=
      ⟨fun h i ↦ pos_of_mul_pos_right (h i) hc'.le, fun h i ↦ mul_pos hc' (h i)⟩
    by_cases hx : ∀ i, 0 < x i
    · rw [harmonicMean_of_forall_pos (hiff.mpr hx), harmonicMean_of_forall_pos hx]
      have hinv : ∑ i : Fin n, (c * x i)⁻¹ = c⁻¹ * ∑ i : Fin n, (x i)⁻¹ := by
        simp_rw [mul_inv, ← Finset.mul_sum]
      rw [hinv, ← div_div, div_inv_eq_mul, mul_comm _ c, mul_div_assoc]
    · simp only [harmonicMean_def, hiff, hx, ↓reduceIte, mul_zero]

/-- Permutation invariance of `harmonicMean` under an equivalence `e : Fin n ≃ Fin n`. -/
theorem harmonicMean_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → ℝ) :
    harmonicMean (x ∘ e) = harmonicMean x := by
  have hiff : (∀ i, 0 < (x ∘ e) i) ↔ (∀ i, 0 < x i) :=
    ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩
  by_cases hx : ∀ i, 0 < x i
  · rw [harmonicMean_of_forall_pos (hiff.mpr hx), harmonicMean_of_forall_pos hx]
    simpa [Function.comp_apply] using
      congrArg ((n : ℝ) / ·) (e.sum_comp (fun i ↦ (x i)⁻¹))
  · simp only [harmonicMean_def, hiff, hx, ↓reduceIte]

/-! ### Arithmetic mean API -/

/-- Nonnegativity of `arithmeticMean` on nonnegative tuples. -/
theorem arithmeticMean_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ arithmeticMean x :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) (Nat.cast_nonneg n)

/-- For `0 < n` and strictly positive entries, `arithmeticMean x` is strictly positive. -/
theorem arithmeticMean_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < arithmeticMean x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  exact div_pos (Finset.sum_pos (fun i _ ↦ hx i) hne) (Nat.cast_pos.mpr hn)

/-- For `0 < n`, the arithmetic mean of the constant tuple `c` equals `c`. -/
@[simp]
theorem arithmeticMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    arithmeticMean (fun _ : Fin n ↦ c) = c := by
  simp [arithmeticMean_def, (Nat.cast_pos.mpr hn).ne']

/-- Homogeneity of `arithmeticMean` under scalar multiplication. -/
theorem arithmeticMean_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    arithmeticMean (fun i ↦ c * x i) = c * arithmeticMean x := by
  rw [arithmeticMean_def, arithmeticMean_def, ← Finset.mul_sum, mul_div_assoc]

/-- Permutation invariance of `arithmeticMean` under an equivalence `e : Fin n ≃ Fin n`. -/
theorem arithmeticMean_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → ℝ) :
    arithmeticMean (x ∘ e) = arithmeticMean x := by
  simp [arithmeticMean_def, e.sum_comp x]

private lemma continuous_sum_fin {n : ℕ} (s : Finset (Fin n)) (f : Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_fin {n : ℕ} (s : Finset (Fin n)) {F : Filter (Fin n → ℝ)}
    (f : Fin n → (Fin n → ℝ) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) F (nhds (L i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `arithmeticMean` on `Fin n → ℝ`. -/
theorem continuous_arithmeticMean (n : ℕ) : Continuous (arithmeticMean (n := n)) := by
  change Continuous fun x : Fin n → ℝ ↦ (∑ i : Fin n, x i) / n
  exact (continuous_sum_fin Finset.univ (fun i x ↦ x i) fun i _ ↦ continuous_apply i).div_const _

/-! ### Quadratic mean API -/

/-- Nonnegativity of `quadraticMean` for any tuple. -/
theorem quadraticMean_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ quadraticMean x :=
  Real.sqrt_nonneg _

/-- The square of `quadraticMean x` equals the average of squares `(∑ i, x i ^ 2) / n`. -/
@[simp]
theorem sq_quadraticMean {n : ℕ} (x : Fin n → ℝ) :
    quadraticMean x ^ 2 = (∑ i : Fin n, x i ^ 2) / n :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n))

/-- For `0 < n` and strictly positive entries, `quadraticMean x` is strictly positive. -/
theorem quadraticMean_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < quadraticMean x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  exact Real.sqrt_pos.mpr
    (div_pos (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hx i)) hne) (Nat.cast_pos.mpr hn))

/-- For `0 < n` and `0 ≤ c`, the quadratic mean of the constant tuple `c` equals `c`. -/
@[simp]
theorem quadraticMean_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    quadraticMean (fun _ : Fin n ↦ c) = c := by
  simp [quadraticMean_def, (Nat.cast_pos.mpr hn).ne', Real.sqrt_sq hc]

/-- Positive homogeneity of `quadraticMean` for `0 ≤ c`. -/
theorem quadraticMean_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    quadraticMean (fun i ↦ c * x i) = c * quadraticMean x := by
  simp [quadraticMean_def, mul_pow, ← Finset.mul_sum, mul_div_assoc,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Permutation invariance of `quadraticMean` under an equivalence `e : Fin n ≃ Fin n`. -/
theorem quadraticMean_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → ℝ) :
    quadraticMean (x ∘ e) = quadraticMean x := by
  simp [quadraticMean_def, e.sum_comp (fun i ↦ x i ^ 2)]

/-- Continuity of `quadraticMean` on `Fin n → ℝ`. -/
theorem continuous_quadraticMean (n : ℕ) : Continuous (quadraticMean (n := n)) := by
  change Continuous fun x : Fin n → ℝ ↦ Real.sqrt ((∑ i : Fin n, x i ^ 2) / n)
  exact Real.continuous_sqrt.comp
    ((continuous_sum_fin Finset.univ (fun i x ↦ x i ^ 2)
      fun i _ ↦ (continuous_apply i).pow 2).div_const _)

/-! ### Power mean API -/

/-- The power mean of order `1` coincides with the arithmetic mean. -/
@[simp]
theorem powerMean_one_eq_arithmeticMean {n : ℕ} (x : Fin n → ℝ) :
    powerMean 1 x = arithmeticMean x := by
  simp [powerMean_def, arithmeticMean_def]

/-- The power mean of order `2` coincides with the quadratic mean. -/
@[simp]
theorem powerMean_two_eq_quadraticMean {n : ℕ} (x : Fin n → ℝ) :
    powerMean 2 x = quadraticMean x := by
  simp only [powerMean_def, quadraticMean_def, Real.rpow_two, one_div, Real.sqrt_eq_rpow]

/-- For `0 < n` and strictly positive entries, the power mean of order `-1` coincides with the
harmonic mean. -/
@[simp]
theorem powerMean_neg_one_eq_harmonicMean {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : powerMean (-1) x = harmonicMean x := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hs0 : (∑ i : Fin n, (x i)⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) hne).ne'
  rw [powerMean_def, harmonicMean_of_forall_pos hx]
  simp only [Real.rpow_neg_one, div_neg, div_one]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [div_mul_div_cancel₀ hn0, div_self hs0]

/-- Positive homogeneity of `powerMean α` for `α ≠ 0`, `0 ≤ c`, and nonnegative entries. -/
theorem powerMean_smul {n : ℕ} {α : ℝ} (hα : α ≠ 0) {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : powerMean α (fun i ↦ c * x i) = c * powerMean α x := by
  have hsum_nonneg : 0 ≤ (∑ i : Fin n, x i ^ α) / n :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) α) (Nat.cast_nonneg n)
  rw [powerMean_def, powerMean_def]
  simp_rw [Real.mul_rpow hc (hx _), ← Finset.mul_sum, mul_div_assoc]
  rw [Real.mul_rpow (Real.rpow_nonneg hc α) hsum_nonneg, ← Real.rpow_mul hc,
    mul_one_div_cancel hα, Real.rpow_one]

/-! ### HM–AM–QM inequalities and ratio properties -/

/-- **Harmonic–arithmetic mean inequality**: for `0 < n` and nonnegative entries,
`harmonicMean x ≤ arithmeticMean x`. -/
theorem harmonicMean_le_arithmeticMean {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : harmonicMean x ≤ arithmeticMean x := by
  rw [harmonicMean_def]
  split_ifs with hpos
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    simpa [arithmeticMean_def] using
      Real.harmonicMean_le_arithmeticMean hne (fun i _ ↦ hpos i)
  · exact arithmeticMean_nonneg hx

/-- **Strict harmonic–arithmetic mean inequality**: for nonnegative entries that are not all
equal, `harmonicMean x < arithmeticMean x`. -/
theorem harmonicMean_lt_arithmeticMean_of_ne {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) : harmonicMean x < arithmeticMean x := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hn : 0 < n := Finset.univ_nonempty_iff.mp hs |> Fin.pos_iff_nonempty.mpr
  rw [harmonicMean_def]
  split_ifs with hpos
  · have hle : (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ ≤ arithmeticMean x := by
      simpa [arithmeticMean_def] using
        Real.harmonicMean_le_arithmeticMean hs (fun i _ ↦ hpos i)
    refine lt_of_le_of_ne hle fun heq ↦ hij ?_
    have heq' : ((Finset.univ : Finset (Fin n)).card : ℝ) / ∑ i : Fin n, (x i)⁻¹ =
        (∑ i : Fin n, x i) / ((Finset.univ : Finset (Fin n)).card : ℝ) := by
      simpa [arithmeticMean_def] using heq
    exact (Real.harmonicMean_eq_arithmeticMean_iff hs (fun i _ ↦ hpos i)).mp heq'
      i₀ (Finset.mem_univ i₀) j₀ (Finset.mem_univ j₀)
  · have hsum_pos : 0 < ∑ i : Fin n, x i := by
      by_cases hi₀ : 0 < x i₀
      · exact Finset.sum_pos' (fun i _ ↦ hx i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      · have hi₀0 : x i₀ = 0 := le_antisymm (not_lt.mp hi₀) (hx i₀)
        have hj₀ : 0 < x j₀ := lt_of_le_of_ne (hx j₀) fun h ↦ hij (hi₀0.trans h)
        exact Finset.sum_pos' (fun i _ ↦ hx i) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
    exact div_pos hsum_pos (Nat.cast_pos.mpr hn)

/-- Exact variance identity `quadraticMean x ^ 2 - arithmeticMean x ^ 2`. -/
private lemma sq_quadraticMean_sub_sq_arithmeticMean {n : ℕ} (x : Fin n → ℝ) :
    quadraticMean x ^ 2 - arithmeticMean x ^ 2 =
      (∑ i : Fin n, (x i - arithmeticMean x) ^ 2) / n := by
  have hvar := Real.sum_sq_div_sub_sq_sum_div (s := Finset.univ) (x := x)
    (a := fun _ : Fin n ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one)
  simp only [div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at hvar
  have hdiv : ((∑ i : Fin n, x i) / n) ^ 2 = ((∑ i : Fin n, x i) ^ 2 / n) / n := by ring
  rw [sq_quadraticMean, arithmeticMean_def, hdiv, ← sub_div, hvar]

/-- **Arithmetic–quadratic mean inequality**: for `0 < n` and any tuple `x : Fin n → ℝ`,
`arithmeticMean x ≤ quadraticMean x`. -/
theorem arithmeticMean_le_quadraticMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    arithmeticMean x ≤ quadraticMean x := by
  have hdiff : 0 ≤ quadraticMean x ^ 2 - arithmeticMean x ^ 2 := by
    rw [sq_quadraticMean_sub_sq_arithmeticMean]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_pos.mpr hn).le
  have hsq : arithmeticMean x ^ 2 ≤ quadraticMean x ^ 2 := sub_nonneg.mp hdiff
  rw [quadraticMean_def]
  exact Real.le_sqrt_of_sq_le (sq_quadraticMean x ▸ hsq)

/-- **Strict arithmetic–quadratic mean inequality**: for any tuple `x : Fin n → ℝ` whose
entries are not all equal, `arithmeticMean x < quadraticMean x`. -/
theorem arithmeticMean_lt_quadraticMean_of_ne {n : ℕ} {x : Fin n → ℝ} (hne : ∃ i j, x i ≠ x j) :
    arithmeticMean x < quadraticMean x := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hn : 0 < n := Finset.univ_nonempty_iff.mp hs |> Fin.pos_iff_nonempty.mpr
  refine lt_of_le_of_ne (arithmeticMean_le_quadraticMean hn x) fun heq ↦ hij ?_
  have hsq : quadraticMean x ^ 2 - arithmeticMean x ^ 2 = 0 := by rw [heq, sub_self]
  rw [sq_quadraticMean_sub_sq_arithmeticMean, div_eq_zero_iff] at hsq
  rcases hsq with hsum | hn0
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum
    have hi₀ : x i₀ = arithmeticMean x :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum i₀ (Finset.mem_univ i₀)))
    have hj₀ : x j₀ = arithmeticMean x :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum j₀ (Finset.mem_univ j₀)))
    exact hi₀.trans hj₀.symm
  · exact absurd hn0 (Nat.cast_pos.mpr hn).ne'

/-- **Strict harmonic–quadratic mean inequality**: for nonnegative entries that are not all
equal, `harmonicMean x < quadraticMean x`. -/
theorem harmonicMean_lt_quadraticMean_of_ne {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) : harmonicMean x < quadraticMean x :=
  (harmonicMean_lt_arithmeticMean_of_ne hx hne).trans (arithmeticMean_lt_quadraticMean_of_ne hne)

/-- Scale invariance of `meanDiffRatio` under positive scalar multiplication `0 < c`. -/
@[simp]
theorem meanDiffRatio_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    meanDiffRatio (fun i ↦ c * x i) = meanDiffRatio x := by
  simp only [meanDiffRatio_def, arithmeticMean_smul, harmonicMean_smul hc.le,
    quadraticMean_smul hc.le, ← mul_sub]
  exact mul_div_mul_left _ _ hc.ne'

/-- Permutation invariance of `meanDiffRatio` under an equivalence `e : Fin n ≃ Fin n`. -/
@[simp]
theorem meanDiffRatio_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → ℝ) :
    meanDiffRatio (x ∘ e) = meanDiffRatio x := by
  simp only [meanDiffRatio_def, arithmeticMean_comp_equiv, harmonicMean_comp_equiv,
    quadraticMean_comp_equiv]

/-- On any non-constant tuple of nonnegative real numbers, `meanDiffRatio x` lies strictly
between `0` and `1`. -/
theorem meanDiffRatio_mem_Ioo_of_ne {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) : meanDiffRatio x ∈ Set.Ioo 0 1 := by
  have hHA : harmonicMean x < arithmeticMean x := harmonicMean_lt_arithmeticMean_of_ne hx hne
  have hAQ : arithmeticMean x < quadraticMean x := arithmeticMean_lt_quadraticMean_of_ne hne
  have hHQ : harmonicMean x < quadraticMean x := hHA.trans hAQ
  rw [Set.mem_Ioo, meanDiffRatio_def]
  exact ⟨div_pos (sub_pos.mpr hHA) (sub_pos.mpr hHQ),
    (div_lt_one (sub_pos.mpr hHQ)).mpr (sub_lt_sub_right hAQ _)⟩

/-! ### Diagonal limit at a positive constant tuple -/

/-- Exact algebraic expansion of `meanDiffRatio (fun i ↦ 1 + δ i)` when `∑ i, δ i = 0`,
`∀ i, 0 < 1 + δ i`, and `0 < ∑ i, δ i ^ 2`. -/
private lemma meanDiffRatio_one_add_eq {n : ℕ} (hn : 0 < n) {δ : Fin n → ℝ}
    (hpos : ∀ i, 0 < 1 + δ i) (hsum0 : ∑ i : Fin n, δ i = 0)
    (hs2 : 0 < ∑ i : Fin n, δ i ^ 2) :
    let S₂ := ∑ i : Fin n, δ i ^ 2
    let R := ∑ i : Fin n, δ i ^ 2 / (1 + δ i)
    meanDiffRatio (fun i ↦ 1 + δ i) =
      ((R / S₂) / (1 + R / n)) / (1 / (quadraticMean (fun i ↦ 1 + δ i) + 1) +
        (R / S₂) / (1 + R / n)) := by
  intro S₂ R
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set z : Fin n → ℝ := fun i ↦ 1 + δ i
  have hA : arithmeticMean z = 1 := by
    rw [arithmeticMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hsum0, add_zero, div_self hn0]
  have hQ_sq : quadraticMean z ^ 2 = 1 + S₂ / n := by
    rw [sq_quadraticMean]
    have hsum_sq : ∑ i : Fin n, z i ^ 2 = (n : ℝ) + S₂ := by
      have hterm : ∀ i : Fin n, z i ^ 2 = 1 + 2 * δ i + δ i ^ 2 := fun i ↦ by dsimp [z]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, hsum0, mul_zero, add_zero]
    rw [hsum_sq, add_div, div_self hn0]
  have hQ_sub : quadraticMean z - 1 = (S₂ / n) / (quadraticMean z + 1) := by
    have hQ1_pos : 0 < quadraticMean z + 1 := add_pos_of_nonneg_of_pos (quadraticMean_nonneg z)
      zero_lt_one
    rw [eq_div_iff hQ1_pos.ne']
    linarith [hQ_sq]
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hpos i).le
  have hnR_pos : 0 < (n : ℝ) + R := add_pos_of_pos_of_nonneg hn_pos hR_nonneg
  have h1R_pos : 0 < 1 + R / n := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg hR_nonneg hn_pos.le)
  have hH_sum : ∑ i : Fin n, (z i)⁻¹ = (n : ℝ) + R := by
    have hterm : ∀ i : Fin n, (z i)⁻¹ = 1 - δ i + δ i ^ 2 / (1 + δ i) := by
      intro i
      have hzi : 1 + δ i ≠ 0 := (hpos i).ne'
      dsimp [z]
      field_simp [hzi]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum0,
      sub_zero]
  have hH_sub : 1 - harmonicMean z = (S₂ / n) * ((R / S₂) / (1 + R / n)) := by
    rw [harmonicMean_of_forall_pos hpos, hH_sum]
    have h1 : 1 - (n : ℝ) / ((n : ℝ) + R) = (R / n) / (1 + R / n) := by
      field_simp [hn0, hnR_pos.ne', h1R_pos.ne']
      ring
    rw [h1]
    field_simp [hn0, hs2.ne', h1R_pos.ne']
    rw [mul_div_cancel_right₀ R hs2.ne']
  have hS2n_pos : 0 < S₂ / n := div_pos hs2 hn_pos
  rw [meanDiffRatio_def, hA]
  have hdecomp : quadraticMean z - harmonicMean z =
      (quadraticMean z - 1) + (1 - harmonicMean z) := by ring
  rw [hdecomp, hH_sub, hQ_sub, div_eq_mul_one_div (S₂ / n) (quadraticMean z + 1), ← mul_add]
  exact mul_div_mul_left _ _ hS2n_pos.ne'

/-- **Diagonal limit of the mean difference ratio**: for `n ≥ 2` and `x > 0`, as
`(x_1, …, x_n) → (x, …, x)` through non-constant tuples, `(A_n - H_n) / (Q_n - H_n) → 2 / 3`. -/
theorem tendsto_meanDiffRatio_const {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (meanDiffRatio (n := n))
      (nhdsWithin (fun _ : Fin n ↦ x) {y : Fin n → ℝ | ∃ i j, y i ≠ y j})
      (nhds (2 / 3)) := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  set c : Fin n → ℝ := fun _ ↦ x
  set S : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∃ i j, y i ≠ y j}
  set F := nhdsWithin c S
  have hAc : arithmeticMean c = x := arithmeticMean_const hn_pos x
  have hcont_A : Continuous (arithmeticMean (n := n)) := continuous_arithmeticMean n
  set δ : (Fin n → ℝ) → Fin n → ℝ := fun y i ↦ y i / arithmeticMean y - 1
  set z : (Fin n → ℝ) → Fin n → ℝ := fun y i ↦ 1 + δ y i
  have hcont_δ : ∀ i : Fin n, ContinuousAt (fun y ↦ δ y i) c := by
    intro i
    exact ((continuous_apply i).continuousAt.div hcont_A.continuousAt
      (hAc.symm ▸ hx.ne')).sub continuousAt_const
  have hval_δ : ∀ i : Fin n, δ c i = 0 := fun i ↦ by
    simp [δ, c, hAc, div_self hx.ne']
  have hcont_z : ContinuousAt z c :=
    continuousAt_pi.mpr fun i ↦ continuousAt_const.add (hcont_δ i)
  have hval_z : z c = fun _ ↦ 1 := by
    ext i
    simp [z, hval_δ i]
  have hcont_inv_z : ∀ i : Fin n, ContinuousAt (fun y ↦ (1 + δ y i)⁻¹) c := by
    intro i
    have h1 : (1 : ℝ) + δ c i ≠ 0 := by simp [hval_δ i]
    exact (continuousAt_const.add (hcont_δ i)).inv₀ h1
  have hval_inv_z : ∀ i : Fin n, (1 + δ c i)⁻¹ = 1 := fun i ↦ by
    simp [hval_δ i]
  have hev_A_pos : ∀ᶠ y in F, 0 < arithmeticMean y :=
    nhdsWithin_le_nhds ((hcont_A.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (hAc.symm ▸ hx))))
  have hev_z_pos : ∀ᶠ y in F, ∀ i : Fin n, 0 < 1 + δ y i := by
    rw [Filter.eventually_all]
    intro i
    have h0 : (0 : ℝ) < 1 + δ c i := by simp [hval_δ i]
    exact nhdsWithin_le_nhds
      ((continuousAt_const.add (hcont_δ i)).preimage_mem_nhds (Ioi_mem_nhds h0))
  have hev_S : ∀ᶠ y in F, y ∈ S := eventually_mem_nhdsWithin
  set S₂ : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, δ y i ^ 2
  set R : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, δ y i ^ 2 / (1 + δ y i)
  have hev_S2_pos : ∀ᶠ y in F, 0 < S₂ y := by
    filter_upwards [hev_A_pos, hev_S] with y hAy ⟨i₀, j₀, hij⟩
    by_cases hδi : δ y i₀ = 0
    · by_cases hδj : δ y j₀ = 0
      · exfalso
        apply hij
        have hyi : y i₀ = arithmeticMean y :=
          (div_eq_one_iff_eq hAy.ne').mp (sub_eq_zero.mp hδi)
        have hyj : y j₀ = arithmeticMean y :=
          (div_eq_one_iff_eq hAy.ne').mp (sub_eq_zero.mp hδj)
        exact hyi.trans hyj.symm
      · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hδj⟩
    · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hδi⟩
  have h_ratio_tendsto : Filter.Tendsto (fun y ↦ R y / S₂ y) F (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_inv : ∀ᶠ y in F, ∀ i : Fin n, dist ((1 + δ y i)⁻¹) 1 < ε / 2 := by
      rw [Filter.eventually_all]
      intro i
      have ht : Filter.Tendsto (fun y ↦ (1 + δ y i)⁻¹) F (nhds 1) := by
        simpa [hval_inv_z i] using (hcont_inv_z i).tendsto.mono_left nhdsWithin_le_nhds
      exact (Metric.tendsto_nhds.mp ht) (ε / 2) (half_pos hε)
    filter_upwards [hev_inv, hev_S2_pos] with y hinv hS2
    have hlow : (1 - ε / 2) * S₂ y ≤ R y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := abs_lt.mp (Real.dist_eq _ _ ▸ hinv i)
      calc
        (1 - ε / 2) * δ y i ^ 2 ≤ (1 + δ y i)⁻¹ * δ y i ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hi.1]) (sq_nonneg _)
        _ = δ y i ^ 2 / (1 + δ y i) := by ring
    have hhigh : R y ≤ (1 + ε / 2) * S₂ y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := abs_lt.mp (Real.dist_eq _ _ ▸ hinv i)
      calc
        δ y i ^ 2 / (1 + δ y i) = (1 + δ y i)⁻¹ * δ y i ^ 2 := by ring
        _ ≤ (1 + ε / 2) * δ y i ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hi.2]) (sq_nonneg _)
    have hhalf_pos : 0 < (ε / 2) * S₂ y := mul_pos (half_pos hε) hS2
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hS2]
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hS2]
      linarith
  have h_Rn_tendsto : Filter.Tendsto (fun y ↦ R y / n) F (nhds 0) := by
    have hsum_tendsto : Filter.Tendsto R F (nhds 0) := by
      have h0 : ∑ _ : Fin n, (0 : ℝ) = 0 := Finset.sum_const_zero
      rw [← h0]
      refine tendsto_sum_fin Finset.univ (fun i y ↦ δ y i ^ 2 / (1 + δ y i)) (fun _ ↦ 0)
        fun i _ ↦ ?_
      have hi : Filter.Tendsto (fun y ↦ δ y i ^ 2 / (1 + δ y i)) F
          (nhds (δ c i ^ 2 / (1 + δ c i))) :=
        (((hcont_δ i).tendsto.pow 2).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hcont_δ i).tendsto)
          (by simp [hval_δ i])).mono_left nhdsWithin_le_nhds
      simpa [hval_δ i] using hi
    simpa using hsum_tendsto.div_const (n : ℝ)
  have h_Q_tendsto : Filter.Tendsto (fun y ↦ quadraticMean (z y)) F (nhds 1) := by
    have hcont_Qz : ContinuousAt (fun y ↦ quadraticMean (z y)) c :=
      (continuous_quadraticMean n).continuousAt.comp hcont_z
    have hval_Qz : quadraticMean (z c) = 1 := by
      rw [hval_z]
      exact quadraticMean_const hn_pos zero_le_one
    simpa [hval_Qz] using hcont_Qz.tendsto.mono_left nhdsWithin_le_nhds
  have h_u_tendsto : Filter.Tendsto (fun y ↦ (R y / S₂ y) / (1 + R y / n)) F (nhds 1) := by
    have h1 : (1 : ℝ) + 0 ≠ 0 := by norm_num
    have hdiv := h_ratio_tendsto.div ((tendsto_const_nhds (x := (1 : ℝ))).add h_Rn_tendsto) h1
    simpa only [Pi.div_def, div_one, add_zero] using hdiv
  have h_v_tendsto : Filter.Tendsto (fun y ↦ 1 / (quadraticMean (z y) + 1)) F (nhds (1 / 2)) := by
    have h2 : (1 : ℝ) + 1 ≠ 0 := by norm_num
    have hinv := (h_Q_tendsto.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ h2
    have hlim : ((1 : ℝ) + 1)⁻¹ = 1 / 2 := by norm_num
    simpa only [one_div, hlim] using hinv
  have h_quot_tendsto : Filter.Tendsto
      (fun y ↦ ((R y / S₂ y) / (1 + R y / n)) /
        (1 / (quadraticMean (z y) + 1) + (R y / S₂ y) / (1 + R y / n)))
      F (nhds (2 / 3)) := by
    have hden : (1 : ℝ) / 2 + 1 ≠ 0 := by norm_num
    have hlim : (1 : ℝ) / (1 / 2 + 1) = 2 / 3 := by norm_num
    rw [← hlim]
    exact h_u_tendsto.div (h_v_tendsto.add h_u_tendsto) hden
  refine h_quot_tendsto.congr' ?_
  filter_upwards [hev_A_pos, hev_z_pos, hev_S2_pos] with y hAy hzy hS2
  have hy_eq : y = fun i ↦ arithmeticMean y * z y i := by
    ext i
    dsimp [z, δ]
    field_simp [hAy.ne']
    ring
  have hsum_δ : ∑ i : Fin n, δ y i = 0 := by
    have hsum_ne : ∑ i : Fin n, y i ≠ 0 := by
      intro h0
      simp [arithmeticMean_def, h0] at hAy
    simp only [δ, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [arithmeticMean_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hsum_ne, sub_self]
  calc
    ((R y / S₂ y) / (1 + R y / n)) /
        (1 / (quadraticMean (z y) + 1) + (R y / S₂ y) / (1 + R y / n))
      = meanDiffRatio (z y) :=
        (meanDiffRatio_one_add_eq hn_pos hzy hsum_δ hS2).symm
    _ = meanDiffRatio (fun i ↦ arithmeticMean y * z y i) :=
        (meanDiffRatio_smul hAy (z y)).symm
    _ = meanDiffRatio y := by rw [← hy_eq]

end Papers.arxiv_2607_24123
