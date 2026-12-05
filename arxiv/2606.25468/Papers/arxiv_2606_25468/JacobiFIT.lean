module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geno Nikolov, "An inequality for Jacobi
   polynomials: a complement to Finite Increment Theorem", arXiv:2606.25468,
   https://arxiv.org/abs/2606.25468. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiConnection
public import Papers.arxiv_2606_25468.ChebyshevFIT
public import Papers.arxiv_2606_25468.Errata

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Jacobi Finite Increment Theorem Inequality and Trigonometric Corollaries

Formalizes the main theorems and corollaries of Geno Nikolov, *An inequality for Jacobi
polynomials: a complement to Finite Increment Theorem* (`arXiv:2606.25468`,
`Complement-to-FIT-Jacobi.tex`):

1. **Finite Increment Theorem residual for Jacobi polynomials**
   (`jacobiFitResidual`, `\eqref{e1.6}`): definition, analytic derivative bridge
   (`jacobiFitResidual_eq_deriv`), linearity under nonnegative connection expansions, symmetric case
   `α = β ≥ 1/2` via `jacobiPoly_eq_sum_jacobiSymmConnCoeff`, case `(i)` (`α ≥ 1/2, β = -1/2`),
   and case `(ii)` (`α ≥ β ≥ 1/2`) via `jacobiPoly_eq_sum_jacobiAlphaConnCoeff`.
2. **Theorem 1.1**:
   `jacobiPoly_fit_ge_of_neg_half`, `jacobiPoly_fit_ge_of_ge`, unified statement
   `jacobiPoly_fit_ge`, analytic derivative form `deriv_eval_jacobiPoly_fit_ge`, strictness on
   `[0, 1)` for `3 ≤ n` unless `α = β = 1/2` (`jacobiPoly_fit_lt`), and equality
   characterization `jacobiPoly_fit_eq_iff`.
3. **Corollary 1.1 and Corollary 2.1**:
   continuous polynomial formulation `trigFitPoly_nonneg` / `trigFitPoly_eq_zero_iff` on
   `[0, π / 2]`, strict positivity of the literal sine-quotient formula `trigFitExpr_pos` on
   `(0, π / 2]`, right-hand limit `tendsto_trigFitExpr_zero` at `θ = 0`, `n = 1` sharpness
   `trigFitExpr_one_eq_zero`, and Chebyshev-II difference inequality `U_one_sub_comb_ge` /
   `U_one_sub_comb_eq_iff`.
4. **Remark 1, necessity, and sharpness witnesses**:
   explicit `(n = 3, α = 2 < β = 3)` polynomial witness outside the sufficient region
   (`jacobiPoly_three_two_three_fit_ge` and `jacobiPoly_three_two_three_fit_eq_iff`), negative
   residual witness at `(n = 3, α = 0, β = 10, x = 0)` (`jacobiPoly_three_zero_ten_fit_neg`), and
   equality sharpness witness at `(n = 5, α = β = 1/2, x = 0)`
   (`jacobiPoly_five_half_half_fit_zero`).

## Main declarations

* `Polynomial.jacobiFitResidual`, `Polynomial.jacobiFitResidual_def`,
  `Polynomial.jacobiFitResidual_eq_deriv`.
* `Polynomial.jacobiPoly_fit_ge_of_neg_half`, `Polynomial.jacobiPoly_fit_ge_of_ge`,
  `Polynomial.jacobiPoly_fit_ge`, `Polynomial.deriv_eval_jacobiPoly_fit_ge`,
  `Polynomial.jacobiPoly_fit_lt`, `Polynomial.jacobiPoly_fit_eq_iff`.
* `Polynomial.Chebyshev.trigFitPoly_nonneg`, `Polynomial.Chebyshev.trigFitPoly_eq_zero_iff`,
  `Polynomial.Chebyshev.trigFitExpr_pos`, `Polynomial.Chebyshev.tendsto_trigFitExpr_zero`,
  `Polynomial.Chebyshev.trigFitExpr_one_eq_zero`, `Polynomial.Chebyshev.U_one_sub_comb_ge`,
  `Polynomial.Chebyshev.U_one_sub_comb_eq_iff`.
* `Polynomial.jacobiPoly_three_two_three_fit_ge`,
  `Polynomial.jacobiPoly_three_two_three_fit_eq_iff`,
  `Polynomial.jacobiPoly_three_zero_ten_fit_neg`,
  `Polynomial.jacobiPoly_five_half_half_fit_zero`.

## Source correspondence

* `Complement-to-FIT-Jacobi.tex`:
  - Section 1 & Section 2.2: `\label{t1.1}` (`\eqref{e1.6}`), `\label{l2.1}` (imported from
    `PaperLib.Analysis.OrthogonalPolynomials.JacobiConnection`), and Remark 1 (lines 446–459).
  - Section 1 & Section 2.3: `\label{c1.1}` (`\eqref{e2.10}`) and `\label{c2.1}` (lines 436–444).

## Formalization Notes

* Line 432 states that equality in `\eqref{e2.10}` occurs only for `θ = π / 2`, whereas equality
  holds at `θ = 0` in the continuous extension and the expression is strictly positive on
  `(0, π / 2]` (see `Papers/arxiv_2606_25468/Errata.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

open Finset Filter
open scoped Polynomial Topology

namespace Papers.arxiv_2606_25468

open Polynomial Polynomial.Chebyshev

/-! ### Section 1: Jacobi Finite Increment Residual and Positive Linear Expansions -/

/-- Finite Increment Theorem residual
`P_n^{(α, β)}(1) - P_n^{(α, β)}(x) - (1 - x) * (P_n^{(α, β)})'(x)` for classical Jacobi
polynomials. -/
@[expose] def jacobiFitResidual (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x -
    (1 - x) * (jacobiPoly ℝ α β n).derivative.eval x

/-- Definitional expansion of `Polynomial.jacobiFitResidual`. -/
theorem jacobiFitResidual_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiFitResidual α β n x =
      (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x -
        (1 - x) * (jacobiPoly ℝ α β n).derivative.eval x :=
  rfl

/-- Analytic derivative bridge for `Polynomial.jacobiFitResidual`. -/
theorem jacobiFitResidual_eq_deriv (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiFitResidual α β n x =
      (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x -
        (1 - x) * deriv (fun t : ℝ ↦ (jacobiPoly ℝ α β n).eval t) x := by
  rw [jacobiFitResidual_def, (jacobiPoly ℝ α β n).deriv]

private lemma jacobiFitResidual_sum_left {n : ℕ} (c : ℕ → ℝ) (α β γ δ : ℝ)
    (hexp : jacobiPoly ℝ α β n = ∑ k ∈ range (n + 1), C (c k) * jacobiPoly ℝ γ δ k) (x : ℝ) :
    jacobiFitResidual α β n x =
      ∑ k ∈ range (n + 1), c k * jacobiFitResidual γ δ k x := by
  have hd : (jacobiPoly ℝ α β n).derivative =
      ∑ k ∈ range (n + 1), C (c k) * (jacobiPoly ℝ γ δ k).derivative := by
    rw [hexp, derivative_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [derivative_C_mul]
  rw [jacobiFitResidual_def, hd, hexp]
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [jacobiFitResidual_def]
  ring

private lemma jacobiFitResidual_nonneg_of_neg_half {α : ℝ} (hα : 1 / 2 ≤ α) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ jacobiFitResidual α (-(1 / 2)) n x := by
  have hexp := jacobiPoly_eq_sum_jacobiAlphaConnCoeff (by norm_num : (-1 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < -(1 / 2)) α n
  rw [jacobiFitResidual_sum_left (jacobiAlphaConnCoeff α (1 / 2) (-(1 / 2)) n)
    α (-(1 / 2)) (1 / 2) (-(1 / 2)) hexp x]
  refine sum_nonneg fun k _ ↦ mul_nonneg
    (jacobiAlphaConnCoeff_nonneg (by norm_num) hα (by norm_num) n k) ?_
  rw [jacobiFitResidual_def]
  linarith [jacobiPoly_half_neg_half_fit_ge k hx]

private lemma jacobiFitResidual_pos_of_neg_half {α : ℝ} (hα : 1 / 2 ≤ α) {n : ℕ}
    (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    0 < jacobiFitResidual α (-(1 / 2)) n x := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le hα with rfl | hgt
  · rw [jacobiFitResidual_def]
    linarith [jacobiPoly_half_neg_half_fit_lt hn2 hx]
  · have hexp := jacobiPoly_eq_sum_jacobiAlphaConnCoeff (by norm_num : (-1 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2)) α n
    rw [jacobiFitResidual_sum_left (jacobiAlphaConnCoeff α (1 / 2) (-(1 / 2)) n)
      α (-(1 / 2)) (1 / 2) (-(1 / 2)) hexp x]
    have hnonneg : ∀ k ∈ range (n + 1),
        0 ≤ jacobiAlphaConnCoeff α (1 / 2) (-(1 / 2)) n k *
          jacobiFitResidual (1 / 2) (-(1 / 2)) k x := fun k _ ↦
      mul_nonneg (jacobiAlphaConnCoeff_nonneg (by norm_num) hα (by norm_num) n k) (by
        rw [jacobiFitResidual_def]
        linarith [jacobiPoly_half_neg_half_fit_ge k (Set.Ico_subset_Icc_self hx)])
    have hn_mem : n ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_self n)
    have hcpos := jacobiAlphaConnCoeff_pos (by norm_num) hgt (by norm_num : (-1 : ℝ) < -(1 / 2))
      (le_refl n)
    have hrpos : 0 < jacobiFitResidual (1 / 2) (-(1 / 2)) n x := by
      rw [jacobiFitResidual_def]
      linarith [jacobiPoly_half_neg_half_fit_lt hn2 hx]
    exact lt_of_lt_of_le (mul_pos hcpos hrpos)
      (single_le_sum hnonneg hn_mem)

private lemma jacobiFitResidual_symm_nonneg {γ : ℝ} (hγ : 1 / 2 ≤ γ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ jacobiFitResidual γ γ n x := by
  have hexp := jacobiPoly_eq_sum_jacobiSymmConnCoeff (by norm_num : (-1 : ℝ) < 1 / 2)
    (by linarith) n
  rw [jacobiFitResidual_sum_left (jacobiSymmConnCoeff γ (1 / 2) n) γ γ (1 / 2) (1 / 2) hexp x]
  refine sum_nonneg fun k _ ↦ mul_nonneg
    (jacobiSymmConnCoeff_nonneg (by norm_num) hγ n k) ?_
  rw [jacobiFitResidual_def]
  linarith [jacobiPoly_half_half_fit_ge k hx]

private lemma jacobiFitResidual_symm_pos {γ : ℝ} (hγ : 1 / 2 ≤ γ) {n : ℕ} (hn : 3 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hxnot : ¬(γ = 1 / 2 ∧ n % 4 = 1 ∧ x = 0)) :
    0 < jacobiFitResidual γ γ n x := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le hγ with rfl | hgt
  · have hbad : ¬(n % 4 = 1 ∧ x = 0) := fun h ↦ hxnot ⟨rfl, h.1, h.2⟩
    rw [jacobiFitResidual_def]
    linarith [jacobiPoly_half_half_fit_lt hn2 hx hbad]
  · have hexp := jacobiPoly_eq_sum_jacobiSymmConnCoeff (by norm_num : (-1 : ℝ) < 1 / 2)
      (by linarith) n
    rw [jacobiFitResidual_sum_left (jacobiSymmConnCoeff γ (1 / 2) n) γ γ (1 / 2) (1 / 2) hexp x]
    have hnonneg : ∀ k ∈ range (n + 1),
        0 ≤ jacobiSymmConnCoeff γ (1 / 2) n k * jacobiFitResidual (1 / 2) (1 / 2) k x :=
      fun k _ ↦ mul_nonneg (jacobiSymmConnCoeff_nonneg (by norm_num) hγ n k) (by
        rw [jacobiFitResidual_def]
        linarith [jacobiPoly_half_half_fit_ge k (Set.Ico_subset_Icc_self hx)])
    by_cases hmod : n % 4 = 1 ∧ x = 0
    · set k₀ : ℕ := n - 2
      have hk₀_le : k₀ ≤ n := Nat.sub_le n 2
      have hk₀_mem : k₀ ∈ range (n + 1) := mem_range.mpr (by omega)
      have hk₀_par : k₀ % 2 = n % 2 := by omega
      have hk₀_ge : 2 ≤ k₀ := by omega
      have hk₀_not : ¬(k₀ % 4 = 1 ∧ x = 0) := fun h ↦ by omega
      have hcpos := jacobiSymmConnCoeff_pos (by norm_num) hgt hk₀_le hk₀_par
      have hrpos : 0 < jacobiFitResidual (1 / 2) (1 / 2) k₀ x := by
        rw [jacobiFitResidual_def]
        linarith [jacobiPoly_half_half_fit_lt hk₀_ge hx hk₀_not]
      exact lt_of_lt_of_le (mul_pos hcpos hrpos) (single_le_sum hnonneg hk₀_mem)
    · have hcpos := jacobiSymmConnCoeff_pos (by norm_num) hgt (le_refl n) rfl
      have hrpos : 0 < jacobiFitResidual (1 / 2) (1 / 2) n x := by
        rw [jacobiFitResidual_def]
        linarith [jacobiPoly_half_half_fit_lt hn2 hx hmod]
      exact lt_of_lt_of_le (mul_pos hcpos hrpos)
        (single_le_sum hnonneg (mem_range.mpr (Nat.lt_succ_self n)))

private lemma jacobiFitResidual_nonneg_of_ge {α β : ℝ} (hβ : 1 / 2 ≤ β) (hβα : β ≤ α) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ jacobiFitResidual α β n x := by
  have hexp := jacobiPoly_eq_sum_jacobiAlphaConnCoeff (γ := β) (β := β) (by linarith)
    (by linarith) α n
  rw [jacobiFitResidual_sum_left (jacobiAlphaConnCoeff α β β n) α β β β hexp x]
  exact sum_nonneg fun k _ ↦ mul_nonneg
    (jacobiAlphaConnCoeff_nonneg (by linarith) hβα (by linarith) n k)
    (jacobiFitResidual_symm_nonneg hβ k hx)

private lemma jacobiFitResidual_pos_of_ge {α β : ℝ} (hβ : 1 / 2 ≤ β) (hβα : β ≤ α) {n : ℕ}
    (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hxnot : ¬(α = 1 / 2 ∧ β = 1 / 2 ∧ n % 4 = 1 ∧ x = 0)) :
    0 < jacobiFitResidual α β n x := by
  rcases eq_or_lt_of_le hβα with rfl | hgt
  · refine jacobiFitResidual_symm_pos hβ hn hx ?_
    rintro ⟨rfl, hmod, h0⟩
    exact hxnot ⟨rfl, rfl, hmod, h0⟩
  · have hexp := jacobiPoly_eq_sum_jacobiAlphaConnCoeff (γ := β) (β := β) (by linarith)
      (by linarith) α n
    rw [jacobiFitResidual_sum_left (jacobiAlphaConnCoeff α β β n) α β β β hexp x]
    have hnonneg : ∀ k ∈ range (n + 1),
        0 ≤ jacobiAlphaConnCoeff α β β n k * jacobiFitResidual β β k x := fun k _ ↦
      mul_nonneg (jacobiAlphaConnCoeff_nonneg (by linarith) hβα (by linarith) n k)
        (jacobiFitResidual_symm_nonneg hβ k (Set.Ico_subset_Icc_self hx))
    by_cases hbeta : β = 1 / 2
    · subst hbeta
      by_cases hmod : n % 4 = 1 ∧ x = 0
      · set k₀ : ℕ := n - 1
        have hk₀_le : k₀ ≤ n := Nat.sub_le n 1
        have hk₀_mem : k₀ ∈ range (n + 1) := mem_range.mpr (by omega)
        have hc₀ := jacobiAlphaConnCoeff_pos (by norm_num : (-1 : ℝ) < 1 / 2) hgt
          (by norm_num : (-1 : ℝ) < 1 / 2) hk₀_le
        have hk₀_ge : 2 ≤ k₀ := by omega
        have hk₀_not : ¬(k₀ % 4 = 1 ∧ x = 0) := fun h ↦ by omega
        have hr₀ : 0 < jacobiFitResidual (1 / 2) (1 / 2) k₀ x := by
          rw [jacobiFitResidual_def]
          linarith [jacobiPoly_half_half_fit_lt hk₀_ge hx hk₀_not]
        exact lt_of_lt_of_le (mul_pos hc₀ hr₀) (single_le_sum hnonneg hk₀_mem)
      · have hcpos := jacobiAlphaConnCoeff_pos (by norm_num : (-1 : ℝ) < 1 / 2) hgt
          (by norm_num : (-1 : ℝ) < 1 / 2) (le_refl n)
        exact lt_of_lt_of_le (mul_pos hcpos (jacobiFitResidual_symm_pos le_rfl hn hx (fun h ↦
          hmod ⟨h.2.1, h.2.2⟩))) (single_le_sum hnonneg (mem_range.mpr (Nat.lt_succ_self n)))
    · have hcpos := jacobiAlphaConnCoeff_pos (α := α) (γ := β) (β := β) (by linarith) hgt
          (by linarith) (le_refl n)
      have hrpos : 0 < jacobiFitResidual β β n x :=
        jacobiFitResidual_symm_pos hβ hn hx (fun h ↦ hbeta h.1)
      exact lt_of_lt_of_le (mul_pos hcpos hrpos)
        (single_le_sum hnonneg (mem_range.mpr (Nat.lt_succ_self n)))

/-! ### Section 2: Finite Increment Theorem for Jacobi Polynomials -/

/-- Finite Increment Theorem inequality for Jacobi polynomials in the regime
`α ≥ 1 / 2`, `β = -1 / 2`, valid for all `n : ℕ` and `x ∈ [0, 1]`. -/
theorem jacobiPoly_fit_ge_of_neg_half {α : ℝ} (hα : 1 / 2 ≤ α) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ α (-(1 / 2)) n).derivative.eval x ≤
      (jacobiPoly ℝ α (-(1 / 2)) n).eval 1 - (jacobiPoly ℝ α (-(1 / 2)) n).eval x := by
  have h := jacobiFitResidual_nonneg_of_neg_half hα n hx
  rw [jacobiFitResidual_def] at h
  linarith

/-- Finite Increment Theorem inequality for Jacobi polynomials in the regime
`α ≥ β ≥ 1 / 2`, valid for all `n : ℕ` and `x ∈ [0, 1]`. -/
theorem jacobiPoly_fit_ge_of_ge {α β : ℝ} (hβ : 1 / 2 ≤ β) (hβα : β ≤ α) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ α β n).derivative.eval x ≤
      (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x := by
  have h := jacobiFitResidual_nonneg_of_ge hβ hβα n hx
  rw [jacobiFitResidual_def] at h
  linarith

/-- Unified Finite Increment Theorem inequality for Jacobi polynomials: whenever
`(1 / 2 ≤ α ∧ β = -(1 / 2)) ∨ (1 / 2 ≤ β ∧ β ≤ α)`, every `n : ℕ` and `x ∈ [0, 1]` satisfy
`(1 - x) * (P_n^{(α, β)})'(x) ≤ P_n^{(α, β)}(1) - P_n^{(α, β)}(x)`. -/
theorem jacobiPoly_fit_ge {α β : ℝ}
    (hparam : (1 / 2 ≤ α ∧ β = -(1 / 2)) ∨ (1 / 2 ≤ β ∧ β ≤ α)) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ α β n).derivative.eval x ≤
      (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x := by
  rcases hparam with ⟨hα, rfl⟩ | ⟨hβ, hβα⟩
  · exact jacobiPoly_fit_ge_of_neg_half hα n hx
  · exact jacobiPoly_fit_ge_of_ge hβ hβα n hx

/-- Analytic derivative form of the Finite Increment Theorem inequality for Jacobi polynomials. -/
theorem deriv_eval_jacobiPoly_fit_ge {α β : ℝ}
    (hparam : (1 / 2 ≤ α ∧ β = -(1 / 2)) ∨ (1 / 2 ≤ β ∧ β ≤ α)) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * deriv (fun t : ℝ ↦ (jacobiPoly ℝ α β n).eval t) x ≤
      (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x := by
  rw [(jacobiPoly ℝ α β n).deriv]
  exact jacobiPoly_fit_ge hparam n hx

/-- Strict Finite Increment Theorem inequality on `[0, 1)` for `3 ≤ n` whenever
`(1 / 2 ≤ α ∧ β = -(1 / 2)) ∨ (1 / 2 ≤ β ∧ β ≤ α)` and `¬(α = 1 / 2 ∧ β = 1 / 2)`. -/
theorem jacobiPoly_fit_lt {α β : ℝ}
    (hparam : (1 / 2 ≤ α ∧ β = -(1 / 2)) ∨ (1 / 2 ≤ β ∧ β ≤ α))
    (hne : ¬(α = 1 / 2 ∧ β = 1 / 2)) {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ α β n).derivative.eval x <
      (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x := by
  have hpos : 0 < jacobiFitResidual α β n x := by
    rcases hparam with ⟨hα, rfl⟩ | ⟨hβ, hβα⟩
    · exact jacobiFitResidual_pos_of_neg_half hα hn hx
    · refine jacobiFitResidual_pos_of_ge hβ hβα hn hx ?_
      rintro ⟨rfl, rfl, _, _⟩
      exact hne ⟨rfl, rfl⟩
  rw [jacobiFitResidual_def] at hpos
  linarith

/-- Equality characterization in the Jacobi Finite Increment Theorem inequality on `[0, 1]` for
`3 ≤ n` when `¬(α = 1 / 2 ∧ β = 1 / 2)`: equality holds if and only if `x = 1`. -/
theorem jacobiPoly_fit_eq_iff {α β : ℝ}
    (hparam : (1 / 2 ≤ α ∧ β = -(1 / 2)) ∨ (1 / 2 ≤ β ∧ β ≤ α))
    (hne : ¬(α = 1 / 2 ∧ β = 1 / 2)) {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ α β n).derivative.eval x =
        (jacobiPoly ℝ α β n).eval 1 - (jacobiPoly ℝ α β n).eval x ↔ x = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by subst h1; simp⟩
  by_contra hx1
  have hlt := jacobiPoly_fit_lt hparam hne hn ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  linarith

/-! ### Section 3: Trigonometric Inequality and Chebyshev-II Corollaries -/

/-- Continuous polynomial extension of the trigonometric inequality
`2n + 1 - (n + 2) * sin(nθ)/sin θ + (n - 1) * sin((n + 1)θ)/sin θ ≥ 0` on `[0, π / 2]`,
expressed via `U_{n - 1}(cos θ)` and `U_n(cos θ)` for all `2 ≤ n`. -/
theorem trigFitPoly_nonneg {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ 2 * (n : ℝ) + 1 - ((n : ℝ) + 2) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos θ) +
      ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval (Real.cos θ) :=
  (erratum_line432_repaired hn hθ).1

/-- Equality characterization for the continuous trigonometric inequality on `[0, π / 2]` when
`2 ≤ n`: equality holds if and only if `θ = 0`. -/
theorem trigFitPoly_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    2 * (n : ℝ) + 1 - ((n : ℝ) + 2) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos θ) +
      ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval (Real.cos θ) = 0 ↔ θ = 0 :=
  (erratum_line432_repaired hn hθ).2

/-- Strict positivity of the literal sine-quotient expression
`2n + 1 - (n + 2) * sin(nθ)/sin θ + (n - 1) * sin((n + 1)θ)/sin θ` on `(0, π / 2]` for `2 ≤ n`.
-/
theorem trigFitExpr_pos {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < 2 * (n : ℝ) + 1 -
      ((n : ℝ) + 2) * (Real.sin ((n : ℝ) * θ) / Real.sin θ) +
      ((n : ℝ) - 1) * (Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ) :=
  erratum_line432_repaired_trig hn hθ

/-- Right-hand limit at `θ = 0` of the literal trigonometric expression
`2n + 1 - (n + 2) * sin(nθ)/sin θ + (n - 1) * sin((n + 1)θ)/sin θ` for `1 ≤ n`: converges to `0`
as `θ → 0⁺`. -/
theorem tendsto_trigFitExpr_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun θ : ℝ ↦ 2 * (n : ℝ) + 1 -
        ((n : ℝ) + 2) * (Real.sin ((n : ℝ) * θ) / Real.sin θ) +
        ((n : ℝ) - 1) * (Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let P : ℝ → ℝ := fun θ ↦ 2 * (n : ℝ) + 1 -
    ((n : ℝ) + 2) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos θ) +
    ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval (Real.cos θ)
  have hcont : Continuous P :=
    (continuous_const.sub (continuous_const.mul
      ((U ℝ ((n - 1 : ℕ) : ℤ)).continuous.comp Real.continuous_cos))).add
      (continuous_const.mul ((U ℝ (n : ℤ)).continuous.comp Real.continuous_cos))
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    rw [Real.cos_zero, U_eval_one, U_eval_one]
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    push_cast
    rw [hn1]
    ring
  have hlim : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hP0] at h
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h1 := U_real_cos_eq_div hsin (n - 1)
  have h2 := U_real_cos_eq_div hsin n
  have hn1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hn1] at h1
  dsimp only [P]
  rw [h1, h2]

/-- Sharpness witness for `2 ≤ n` in the trigonometric inequality: when `n = 1`, the sine-quotient
expression vanishes identically wherever `Real.sin θ ≠ 0`. -/
theorem trigFitExpr_one_eq_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    2 * (1 : ℝ) + 1 - ((1 : ℝ) + 2) * (Real.sin ((1 : ℝ) * θ) / Real.sin θ) +
      ((1 : ℝ) - 1) * (Real.sin (((1 : ℝ) + 1) * θ) / Real.sin θ) = 0 := by
  rw [one_mul, div_self hsin]; ring

/-- Chebyshev-II difference inequality equivalent to the trigonometric inequality: for `2 ≤ n` and
`x ∈ [0, 1]`, `(n - 1) * (U_n(1) - U_n(x)) ≤ (n + 2) * (U_{n - 1}(1) - U_{n - 1}(x))`. -/
theorem U_one_sub_comb_ge {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((n : ℝ) - 1) * ((U ℝ (n : ℤ)).eval 1 - (U ℝ (n : ℤ)).eval x) ≤
      ((n : ℝ) + 2) * ((U ℝ ((n - 1 : ℕ) : ℤ)).eval 1 - (U ℝ ((n - 1 : ℕ) : ℤ)).eval x) := by
  have hW := W_eval_one_sub_eval_ge n hx
  have hcomb := W_fitResidual_eq_U_comb n x
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hU1n : (U ℝ (n : ℤ)).eval 1 = (n : ℝ) + 1 := by simp [U_eval_one]
  have hU1p : (U ℝ ((n - 1 : ℕ) : ℤ)).eval 1 = (n : ℝ) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    simp [U_eval_one, hn1]
  rw [← hcast] at hcomb
  rw [hU1n, hU1p]
  linarith

/-- Equality characterization in `U_one_sub_comb_ge` for `2 ≤ n` and `x ∈ [0, 1]`: equality holds
if and only if `x = 1`. -/
theorem U_one_sub_comb_eq_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((n : ℝ) - 1) * ((U ℝ (n : ℤ)).eval 1 - (U ℝ (n : ℤ)).eval x) =
      ((n : ℝ) + 2) * ((U ℝ ((n - 1 : ℕ) : ℤ)).eval 1 - (U ℝ ((n - 1 : ℕ) : ℤ)).eval x) ↔
      x = 1 := by
  have heq := W_eval_one_sub_eval_eq_iff hn hx
  have hcomb := W_fitResidual_eq_U_comb n x
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hU1n : (U ℝ (n : ℤ)).eval 1 = (n : ℝ) + 1 := by simp [U_eval_one]
  have hU1p : (U ℝ ((n - 1 : ℕ) : ℤ)).eval 1 = (n : ℝ) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    simp [U_eval_one, hn1]
  rw [← hcast] at hcomb
  have hbridge : ((n : ℝ) - 1) * ((U ℝ (n : ℤ)).eval 1 - (U ℝ (n : ℤ)).eval x) =
        ((n : ℝ) + 2) * ((U ℝ ((n - 1 : ℕ) : ℤ)).eval 1 - (U ℝ ((n - 1 : ℕ) : ℤ)).eval x) ↔
      (1 - x) * (W ℝ n).derivative.eval x = (W ℝ n).eval 1 - (W ℝ n).eval x := by
    rw [hU1n, hU1p]
    constructor <;> intro h <;> linarith
  exact hbridge.trans heq

/-! ### Section 4: Remark 1 Witness, Necessity Counterexample, and Equality Sharpness -/

private lemma jacobiPoly_eval_two_three_three (x : ℝ) :
    (jacobiPoly ℝ 2 3 3).eval x = (165 / 8) * x ^ 3 - (45 / 8) * x ^ 2 - (45 / 8) * x + 5 / 8 := by
  rw [jacobiPoly_def, eval_finsetSum, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one]
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Ring.choose_zero_right, eval_mul, eval_C,
    eval_pow, eval_sub, eval_add, eval_X, eval_one]
  have h5 : (2 : ℝ) + 3 = ((5 : ℕ) : ℝ) := by norm_num
  have h6 : (3 : ℝ) + 3 = ((6 : ℕ) : ℝ) := by norm_num
  rw [h5, h6, Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast,
    Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast]
  norm_num [show Nat.choose 5 1 = 5 by decide, show Nat.choose 5 2 = 10 by decide,
    show Nat.choose 5 3 = 10 by decide, show Nat.choose 6 1 = 6 by decide,
    show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide]
  ring

private lemma jacobiPoly_two_three_three_eq :
    jacobiPoly ℝ 2 3 3 =
      C (165 / 8 : ℝ) * X ^ 3 - C (45 / 8 : ℝ) * X ^ 2 - C (45 / 8 : ℝ) * X + C (5 / 8 : ℝ) := by
  apply eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono fun x _ ↦ ?_
  change (jacobiPoly ℝ 2 3 3).eval x =
    (C (165 / 8 : ℝ) * X ^ 3 - C (45 / 8 : ℝ) * X ^ 2 - C (45 / 8 : ℝ) * X + C (5 / 8 : ℝ)).eval x
  simp only [jacobiPoly_eval_two_three_three, eval_add, eval_sub, eval_mul, eval_C, eval_pow,
    eval_X]

private lemma jacobiFitResidual_two_three_three (x : ℝ) :
    jacobiFitResidual 2 3 3 x = (1 - x) ^ 2 * (15 + (165 / 4) * x) := by
  rw [jacobiFitResidual_def, jacobiPoly_two_three_three_eq]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, add_zero, Nat.cast_ofNat, eval_add, eval_sub,
    eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Concrete witness outside the parameter region of the main inequality: for `n = 3` and
`α = 2 < 3 = β`, the Jacobi Finite Increment Theorem inequality still holds on `[0, 1]`. -/
theorem jacobiPoly_three_two_three_fit_ge {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ 2 3 3).derivative.eval x ≤
      (jacobiPoly ℝ 2 3 3).eval 1 - (jacobiPoly ℝ 2 3 3).eval x := by
  have h := jacobiFitResidual_two_three_three x
  rw [jacobiFitResidual_def] at h
  have hnonneg : 0 ≤ (1 - x) ^ 2 * (15 + (165 / 4) * x) := by
    have hx0 := hx.1
    positivity
  linarith

/-- Equality characterization for the `(n = 3, α = 2, β = 3)` witness on `[0, 1]`: equality holds
if and only if `x = 1`. -/
theorem jacobiPoly_three_two_three_fit_eq_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ 2 3 3).derivative.eval x =
      (jacobiPoly ℝ 2 3 3).eval 1 - (jacobiPoly ℝ 2 3 3).eval x ↔ x = 1 := by
  have h := jacobiFitResidual_two_three_three x
  rw [jacobiFitResidual_def] at h
  constructor
  · intro heq
    have hz : (1 - x) ^ 2 * (15 + (165 / 4) * x) = 0 := by linarith
    rcases mul_eq_zero.mp hz with hsq | hlin
    · linarith [sq_eq_zero_iff.mp hsq]
    · linarith [hx.1]
  · intro h1
    subst h1
    simp

/-- Parameter-condition sharpness witness: for `n = 3, α = 0, β = 10` (with `α < 1 / 2` and
`α < β`), the Finite Increment Theorem inequality fails at `x = 0 ∈ [0, 1]` with residual
`-245 / 4 < 0`. -/
theorem jacobiPoly_three_zero_ten_fit_neg :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (jacobiPoly ℝ 0 10 3).eval 1 - (jacobiPoly ℝ 0 10 3).eval 0 <
        (1 - (0 : ℝ)) * (jacobiPoly ℝ 0 10 3).derivative.eval 0 := by
  have hP010 : jacobiPoly ℝ 0 10 3 =
      C (70 : ℝ) * X ^ 3 - C (525 / 4 : ℝ) * X ^ 2 + C (147 / 2 : ℝ) * X - C (45 / 4 : ℝ) := by
    apply eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun x _ ↦ ?_
    change (jacobiPoly ℝ 0 10 3).eval x =
      (C (70 : ℝ) * X ^ 3 - C (525 / 4 : ℝ) * X ^ 2 + C (147 / 2 : ℝ) * X -
        C (45 / 4 : ℝ)).eval x
    rw [jacobiPoly_def, eval_finsetSum, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_one]
    simp only [Nat.cast_ofNat, zero_add, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Ring.choose_zero_right, eval_mul, eval_C,
      eval_pow, eval_sub, eval_add, eval_X, eval_one]
    have h10 : (10 : ℝ) + 3 = ((13 : ℕ) : ℝ) := by norm_num
    have h03 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h10, h03, Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast,
      Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast]
    norm_num [show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide,
      show Nat.choose 3 3 = 1 by decide, show Nat.choose 13 1 = 13 by decide,
      show Nat.choose 13 2 = 78 by decide, show Nat.choose 13 3 = 286 by decide]
    ring
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [hP010]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, sub_zero, Nat.cast_ofNat, eval_sub, eval_add,
    eval_mul, eval_C, eval_pow, eval_X]
  norm_num

/-- Sharpness of excluding `α = β = 1 / 2` from the uniqueness of `x = 1` equality: at
`n = 5, α = 1 / 2, β = 1 / 2`, equality also occurs at `x = 0`. -/
theorem jacobiPoly_five_half_half_fit_zero :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - (0 : ℝ)) * (jacobiPoly ℝ (1 / 2) (1 / 2) 5).derivative.eval 0 =
        (jacobiPoly ℝ (1 / 2) (1 / 2) 5).eval 1 - (jacobiPoly ℝ (1 / 2) (1 / 2) 5).eval 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  exact (jacobiPoly_half_half_fit_eq_iff (n := 5) (by omega)
    ⟨le_rfl, zero_le_one⟩).mpr (Or.inr ⟨by decide, rfl⟩)

end Papers.arxiv_2606_25468
