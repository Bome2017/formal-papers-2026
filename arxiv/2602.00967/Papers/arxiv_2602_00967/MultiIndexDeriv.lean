module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Probability.Distributions.MultivariateHermite.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

import Mathlib.Data.Nat.Choose.Sum

/-!
# Multi-Index Binomial Inversion, Partial Derivatives, and Polynomial Taylor Formulas

This module develops multi-index binomial combinatorics, multi-index partial derivative operators
$\partial^\alpha$, and multivariate polynomial Taylor formulas used in Sections 3–6 of Philipp J.
di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and
$K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), reusing
`MvPolynomial.multiFactorial` from `PaperLib.Analysis.MvPolynomial.FischerInner.Basic`,
`Finsupp.multiChoose` from `PaperLib.Probability.Distributions.MultivariateHermite.Basic`, and
`MvPolynomial.multiPDeriv` from `PaperLib.Analysis.Complex.HalfPlaneStability.Preservers`,
proved under standard Lean axioms.

## Main declarations

- **Multi-index factorials, binomial coefficients, and binomial inversion**:
  - `Papers.arxiv_2602_00967.multiFactorial_eq_prod`,
    `Papers.arxiv_2602_00967.multiFactorial_add_of_disjoint` (extending
    `MvPolynomial.multiFactorial`).
  - `Papers.arxiv_2602_00967.multiChoose_pos_of_le`,
    `Papers.arxiv_2602_00967.multiChoose_eq_prod`,
    `Papers.arxiv_2602_00967.multiChoose_mul` (extending `Finsupp.multiChoose`).
  - `Papers.arxiv_2602_00967.sum_Iic_sum_Iic`,
    `Papers.arxiv_2602_00967.sum_Iic_neg_one_pow_multiChoose`,
    `Papers.arxiv_2602_00967.sum_Icc_neg_one_pow_sub_right_multiChoose`,
    `Papers.arxiv_2602_00967.sum_Icc_neg_one_pow_sub_left_multiChoose`,
    `Papers.arxiv_2602_00967.multiChoose_inversion_left`,
    `Papers.arxiv_2602_00967.multiChoose_inversion_right`,
    `Papers.arxiv_2602_00967.multiChoose_inversion_iff`.
- **Multi-index partial derivative operators** (extending `MvPolynomial.multiPDeriv`):
  - `Papers.arxiv_2602_00967.multiPDeriv_eq_multiFactorial_smul_hasseDeriv`,
    `Papers.arxiv_2602_00967.multiPDeriv_monomial_eq_multiChoose`,
    `Papers.arxiv_2602_00967.multiPDeriv_monomial_of_not_le`,
    `Papers.arxiv_2602_00967.coeff_multiPDeriv_eq_multiChoose`,
    `Papers.arxiv_2602_00967.support_multiPDeriv_subset`,
    `Papers.arxiv_2602_00967.finite_setOf_multiPDeriv_ne_zero`,
    `Papers.arxiv_2602_00967.multiPDeriv_eq_zero_of_notMem_biUnion_Iic`.
- **Multivariate Taylor expansion and shifted monomial derivatives**:
  - `Papers.arxiv_2602_00967.multiPDeriv_monomial_div_of_le`,
    `Papers.arxiv_2602_00967.eval_add_eq_finsum_multiPDeriv`,
    `Papers.arxiv_2602_00967.eval_add_eq_sum_multiPDeriv`,
    `Papers.arxiv_2602_00967.eval_add_euclideanSpace_eq_finsum_multiPDeriv`,
    `Papers.arxiv_2602_00967.eval_add_euclideanSpace_eq_sum_multiPDeriv`,
    `Papers.arxiv_2602_00967.eval_multiPDeriv_prod_X_sub_C_pow`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`):

- Section 3 (, lines 324–439): multi-index partial derivative operators
  $\partial^\alpha$ (`MvPolynomial.multiPDeriv`), degree bounds
  (`MvPolynomial.totalDegree_multiPDeriv_le`), and multi-index binomial inversion
  (`multiChoose_inversion_iff`) underlying Theorem 3.1, Lemma 3.2, and Corollary 3.4.
- Section 4 (, lines 528–568): multivariate polynomial Taylor expansion
  (`eval_add_euclideanSpace_eq_sum_multiPDeriv`) underlying Definition 4.4 and Theorem 4.5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_00967

open MvPolynomial
open scoped BigOperators

/-! ### Multi-index factorials and binomial coefficients -/

section MultiIndexCombinatorics

variable {σ : Type*}

/-- Over a finite index type `σ`, `MvPolynomial.multiFactorial α` equals the full product
`∏ i : σ, (α i).factorial`. -/
theorem multiFactorial_eq_prod [Fintype σ] (α : σ →₀ ℕ) :
    multiFactorial α = ∏ i : σ, (α i).factorial := by
  rw [multiFactorial_def]
  exact Finsupp.prod_fintype α _ fun _ ↦ Nat.factorial_zero

/-- Multiplication of `MvPolynomial.multiFactorial` across multi-indices with disjoint supports. -/
theorem multiFactorial_add_of_disjoint {α β : σ →₀ ℕ} (h : Disjoint α.support β.support) :
    multiFactorial (α + β) = multiFactorial α * multiFactorial β := by
  classical
  rw [multiFactorial_def, multiFactorial_def, multiFactorial_def,
    Finsupp.prod_of_support_subset (α + β) Finsupp.support_add _ (fun _ _ ↦ Nat.factorial_zero),
    Finset.prod_union h]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi)]
  · exact Finset.prod_congr rfl fun i hi ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp h hi)]

/-- For $\beta \le \alpha$, the multi-index binomial coefficient `Finsupp.multiChoose α β` is
strictly positive. -/
theorem multiChoose_pos_of_le {α β : σ →₀ ℕ} (h : β ≤ α) :
    0 < Finsupp.multiChoose α β := by
  rw [Finsupp.multiChoose_def]
  exact Finset.prod_pos fun i _ ↦ Nat.choose_pos (h i)

/-- Over a finite index type `σ`, `Finsupp.multiChoose α β` equals
`∏ i : σ, (α i).choose (β i)`. -/
theorem multiChoose_eq_prod [Fintype σ] (α β : σ →₀ ℕ) :
    Finsupp.multiChoose α β = ∏ i : σ, (α i).choose (β i) := by
  rw [Finsupp.multiChoose_def]
  exact Finsupp.prod_fintype β _ fun _ ↦ Nat.choose_zero_right _

/-- Absorption identity $\binom{\alpha}{\beta} \binom{\beta}{\gamma} =
\binom{\alpha}{\gamma} \binom{\alpha - \gamma}{\beta - \gamma}$ for $\gamma \le \beta \le \alpha$.
-/
theorem multiChoose_mul {α β γ : σ →₀ ℕ} (hγβ : γ ≤ β) (hβα : β ≤ α) :
    Finsupp.multiChoose α β * Finsupp.multiChoose β γ =
      Finsupp.multiChoose α γ * Finsupp.multiChoose (α - γ) (β - γ) := by
  classical
  have hγα : γ ≤ α := hγβ.trans hβα
  have hsub : (β - γ).support ⊆ α.support :=
    Finsupp.support_tsub.trans (Finsupp.support_mono hβα)
  rw [Finsupp.multiChoose_def, Finsupp.multiChoose_def, Finsupp.multiChoose_def,
    Finsupp.multiChoose_def,
    Finsupp.prod_of_support_subset β (Finsupp.support_mono hβα) _
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset γ (Finsupp.support_mono hγα) _
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset γ (Finsupp.support_mono hγα) _
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset (β - γ) hsub _ (fun _ _ ↦ Nat.choose_zero_right _),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.choose_mul (n := α i) (hγβ i)

private lemma multiChoose_add_of_disjoint {α₁ α₂ β₁ β₂ : σ →₀ ℕ}
    (hα : Disjoint α₁.support α₂.support) (hβ₁ : β₁ ≤ α₁) (hβ₂ : β₂ ≤ α₂) :
    Finsupp.multiChoose (α₁ + α₂) (β₁ + β₂) =
      Finsupp.multiChoose α₁ β₁ * Finsupp.multiChoose α₂ β₂ := by
  classical
  have hdisj : Disjoint β₁.support β₂.support :=
    hα.mono (Finsupp.support_mono hβ₁) (Finsupp.support_mono hβ₂)
  rw [Finsupp.multiChoose_def, Finsupp.multiChoose_def, Finsupp.multiChoose_def,
    Finsupp.prod_of_support_subset (β₁ + β₂) Finsupp.support_add _
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hα₂i := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp hα (Finsupp.support_mono hβ₁ hi))
    simp [hα₂i, Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hi)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hα₁i := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp hα (Finsupp.support_mono hβ₂ hi))
    simp [hα₁i, Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hi)]

end MultiIndexCombinatorics

section MultiIndexBinomialInversion

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

/-- Fubini-type interchange of triangular finite sums over multi-index order intervals:
$\sum_{\beta \le \alpha} \sum_{\gamma \le \beta} F(\beta, \gamma) =
\sum_{\gamma \le \alpha} \sum_{\gamma \le \beta \le \alpha} F(\beta, \gamma)$. -/
theorem sum_Iic_sum_Iic {M : Type*} [AddCommMonoid M]
    (α : σ →₀ ℕ) (F : (σ →₀ ℕ) → (σ →₀ ℕ) → M) :
    ∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic β, F β γ =
      ∑ γ ∈ Finset.Iic α, ∑ β ∈ Finset.Icc γ α, F β γ := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨β, γ⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Icc] at hx ⊢
    exact ⟨hx.2.trans hx.1, hx.2, hx.1⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
    cases heq
    rfl
  · rintro ⟨γ, β⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Icc] at hy
    exact ⟨⟨β, γ⟩, by simp [hy.2.1, hy.2.2], rfl⟩
  · rintro ⟨_, _⟩ _
    rfl

/-- Alternating sum of multi-index binomial coefficients over the order ideal
$\{\beta \mid \beta \le \alpha\}$: $\sum_{\beta \le \alpha} (-1)^{|\beta|} \binom{\alpha}{\beta}$
equals $1$ if $\alpha = 0$ and $0$ otherwise. -/
theorem sum_Iic_neg_one_pow_multiChoose (α : σ →₀ ℕ) :
    ∑ β ∈ Finset.Iic α, (-1 : R) ^ (β.sum fun _ k ↦ k) * (Finsupp.multiChoose α β : R) =
      if α = 0 then 1 else 0 := by
  induction α using Finsupp.induction with
  | zero =>
    have h0 : Finset.Iic (0 : σ →₀ ℕ) = {0} := by ext x; simp
    simp [h0]
  | single_add i m μ hi hm _ =>
    have hne : Finsupp.single i m + μ ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h i
      simp [Finsupp.notMem_support_iff.mp hi, hm] at this
    rw [ite_eq_right hne]
    have hdisj : Disjoint (Finsupp.single i m).support μ.support := by
      rw [Finsupp.support_single i hm]; exact Finset.disjoint_singleton_left.mpr hi
    have hμi : μ i = 0 := Finsupp.notMem_support_iff.mp hi
    have hbij :
        ∑ β ∈ Finset.Iic (Finsupp.single i m + μ),
            (-1 : R) ^ (β.sum fun _ k ↦ k) *
              (Finsupp.multiChoose (Finsupp.single i m + μ) β : R) =
          ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.Iic μ,
            ((-1 : R) ^ p.1 * (m.choose p.1 : R)) *
              ((-1 : R) ^ (p.2.sum fun _ k ↦ k) * (Finsupp.multiChoose μ p.2 : R)) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ Finsupp.single i p.1 + p.2) ?_ ?_ ?_ ?_
      · rintro ⟨k, δ⟩ hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Iic] at hp
        refine Finset.mem_Iic.mpr fun j ↦ ?_
        rcases eq_or_ne j i with rfl | hji
        · have hδj : δ j = 0 := le_antisymm ((hp.2 j).trans hμi.le) (Nat.zero_le _)
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hμi, hδj, add_zero]; omega
        · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, zero_add]; exact hp.2 j
      · rintro ⟨k₁, δ₁⟩ hp₁ ⟨k₂, δ₂⟩ hp₂ heq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Iic] at hp₁ hp₂
        have hδ₁i : δ₁ i = 0 := le_antisymm ((hp₁.2 i).trans hμi.le) (Nat.zero_le _)
        have hδ₂i : δ₂ i = 0 := le_antisymm ((hp₂.2 i).trans hμi.le) (Nat.zero_le _)
        have hk : k₁ = k₂ := by simpa [hδ₁i, hδ₂i] using DFunLike.congr_fun heq i
        subst hk; exact Prod.ext rfl (add_left_cancel heq)
      · intro β hβ
        rw [Finset.mem_Iic] at hβ
        refine ⟨(β i, β.erase i), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Iic]
          refine ⟨by have := hβ i; simp only [Finsupp.add_apply, Finsupp.single_eq_same, hμi,
            add_zero] at this; omega, fun j ↦ ?_⟩
          rcases eq_or_ne j i with rfl | hji
          · simp
          · simpa [Finsupp.erase_ne hji, Finsupp.single_eq_of_ne hji] using hβ j
        · ext j; rcases eq_or_ne j i with rfl | hji <;>
            simp [Finsupp.erase_ne, Finsupp.single_eq_of_ne, *]
      · rintro ⟨k, δ⟩ hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Iic] at hp
        have hk_le : Finsupp.single i k ≤ Finsupp.single i m :=
          Finsupp.single_le_iff.mpr (by rw [Finsupp.single_eq_same]; omega)
        have hch := multiChoose_add_of_disjoint hdisj hk_le hp.2
        have hch_s :
            Finsupp.multiChoose (Finsupp.single i m) (Finsupp.single i k) = m.choose k := by
          rw [Finsupp.multiChoose_single, Finsupp.single_eq_same]
        rw [hch, hch_s, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, pow_add, Nat.cast_mul]; ring
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hzero : ∑ x ∈ Finset.range (m + 1), (-1 : R) ^ x * (m.choose x : R) = 0 := by
      simpa only [neg_add_cancel, zero_pow hm, one_pow, mul_one] using (add_pow (-1 : R) 1 m).symm
    rw [hzero, zero_mul]

/-- Orthogonality of multi-index binomial coefficients over $[\gamma, \alpha]$ with sign
$(-1)^{|\beta - \gamma|}$. -/
theorem sum_Icc_neg_one_pow_sub_right_multiChoose {α γ : σ →₀ ℕ} (h : γ ≤ α) :
    ∑ β ∈ Finset.Icc γ α,
        (-1 : R) ^ ((β - γ).sum fun _ k ↦ k) *
          (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R) =
      if γ = α then 1 else 0 := by
  have hbij :
      ∑ β ∈ Finset.Icc γ α,
          (-1 : R) ^ ((β - γ).sum fun _ k ↦ k) *
            (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R) =
        (Finsupp.multiChoose α γ : R) *
          ∑ δ ∈ Finset.Iic (α - γ),
            (-1 : R) ^ (δ.sum fun _ k ↦ k) * (Finsupp.multiChoose (α - γ) δ : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun β _ ↦ β - γ) ?_ ?_ ?_ ?_
    · intro β hβ
      exact Finset.mem_Iic.mpr (tsub_le_tsub_right (Finset.mem_Icc.mp hβ).2 γ)
    · intro β₁ hβ₁ β₂ hβ₂ heq
      rw [← tsub_add_cancel_of_le (Finset.mem_Icc.mp hβ₁).1, heq,
        tsub_add_cancel_of_le (Finset.mem_Icc.mp hβ₂).1]
    · intro δ hδ
      refine ⟨δ + γ, Finset.mem_Icc.mpr ⟨le_add_left le_rfl,
        add_le_of_le_tsub_right_of_le h (Finset.mem_Iic.mp hδ)⟩, add_tsub_cancel_right δ γ⟩
    · intro β hβ
      rw [Finset.mem_Icc] at hβ
      have hmulR : (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R) =
          (Finsupp.multiChoose α γ : R) * (Finsupp.multiChoose (α - γ) (β - γ) : R) := by
        simpa only [Nat.cast_mul] using
          congrArg (Nat.cast (R := R)) (multiChoose_mul hβ.1 hβ.2)
      rw [mul_assoc, hmulR]; ring
  rw [hbij, sum_Iic_neg_one_pow_multiChoose]
  have heq : (α - γ = 0) ↔ γ = α :=
    tsub_eq_zero_iff_le.trans ⟨fun h' ↦ le_antisymm h h', fun h' ↦ h' ▸ le_rfl⟩
  by_cases hγα : γ = α
  · subst hγα; simp
  · rw [ite_eq_right (mt heq.mp hγα), ite_eq_right hγα, mul_zero]

/-- Orthogonality of multi-index binomial coefficients over $[\gamma, \alpha]$ with sign
$(-1)^{|\alpha - \beta|}$. -/
theorem sum_Icc_neg_one_pow_sub_left_multiChoose {α γ : σ →₀ ℕ} (h : γ ≤ α) :
    ∑ β ∈ Finset.Icc γ α,
        (-1 : R) ^ ((α - β).sum fun _ k ↦ k) *
          (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R) =
      if γ = α then 1 else 0 := by
  have hsign : ∀ β ∈ Finset.Icc γ α,
      (-1 : R) ^ ((α - β).sum fun _ k ↦ k) *
          (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R) =
        (-1 : R) ^ ((α - γ).sum fun _ k ↦ k) *
          ((-1 : R) ^ ((β - γ).sum fun _ k ↦ k) *
            (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R)) := by
    intro β hβ
    rw [Finset.mem_Icc] at hβ
    have hsum : ((α - γ).sum fun _ k ↦ k) =
        ((α - β).sum fun _ k ↦ k) + ((β - γ).sum fun _ k ↦ k) := by
      rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        tsub_add_tsub_cancel hβ.2 hβ.1]
    have hsq : ((-1 : R) ^ ((β - γ).sum fun _ k ↦ k)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hsum, pow_add]
    calc
      (-1 : R) ^ ((α - β).sum fun _ k ↦ k) *
            (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R)
          = (-1 : R) ^ ((α - β).sum fun _ k ↦ k) *
              ((-1 : R) ^ ((β - γ).sum fun _ k ↦ k)) ^ 2 *
              (Finsupp.multiChoose α β : R) * (Finsupp.multiChoose β γ : R) := by
            rw [hsq, mul_one]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum,
    sum_Icc_neg_one_pow_sub_right_multiChoose h]
  by_cases hγα : γ = α
  · subst hγα; simp
  · rw [ite_eq_right hγα, mul_zero]

/-- Left multi-index binomial inversion over any commutative ring. -/
theorem multiChoose_inversion_left (f : (σ →₀ ℕ) → R) (α : σ →₀ ℕ) :
    ∑ β ∈ Finset.Iic α,
        (-1 : R) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : R) *
          (∑ γ ∈ Finset.Iic β, (Finsupp.multiChoose β γ : R) * f γ) =
      f α := by
  simp_rw [Finset.mul_sum]
  rw [sum_Iic_sum_Iic]
  have hinner : ∀ γ ∈ Finset.Iic α,
      ∑ β ∈ Finset.Icc γ α,
          (-1 : R) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : R) *
            ((Finsupp.multiChoose β γ : R) * f γ) =
        if γ = α then f α else 0 := by
    intro γ hγ
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, sum_Icc_neg_one_pow_sub_left_multiChoose (Finset.mem_Iic.mp hγ)]
    split_ifs with hγα
    · subst hγα; exact one_mul _
    · exact zero_mul _
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Right multi-index binomial inversion over any commutative ring. -/
theorem multiChoose_inversion_right (f : (σ →₀ ℕ) → R) (α : σ →₀ ℕ) :
    ∑ β ∈ Finset.Iic α,
        (Finsupp.multiChoose α β : R) *
          (∑ γ ∈ Finset.Iic β,
            (-1 : R) ^ ((β - γ).sum fun _ k ↦ k) * (Finsupp.multiChoose β γ : R) * f γ) =
      f α := by
  simp_rw [Finset.mul_sum]
  rw [sum_Iic_sum_Iic]
  have hinner : ∀ γ ∈ Finset.Iic α,
      ∑ β ∈ Finset.Icc γ α,
          (Finsupp.multiChoose α β : R) *
            ((-1 : R) ^ ((β - γ).sum fun _ k ↦ k) * (Finsupp.multiChoose β γ : R) * f γ) =
        if γ = α then f α else 0 := by
    intro γ hγ
    have hcomm : ∀ β ∈ Finset.Icc γ α,
        (Finsupp.multiChoose α β : R) *
            ((-1 : R) ^ ((β - γ).sum fun _ k ↦ k) * (Finsupp.multiChoose β γ : R) * f γ) =
          ((-1 : R) ^ ((β - γ).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : R) *
            (Finsupp.multiChoose β γ : R)) * f γ := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hcomm, ← Finset.sum_mul,
      sum_Icc_neg_one_pow_sub_right_multiChoose (Finset.mem_Iic.mp hγ)]
    split_ifs with hγα
    · subst hγα; exact one_mul _
    · exact zero_mul _
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Equivalence form of multi-index binomial inversion over any commutative ring. -/
theorem multiChoose_inversion_iff (t c : (σ →₀ ℕ) → R) :
    (∀ α : σ →₀ ℕ, t α = ∑ β ∈ Finset.Iic α, (Finsupp.multiChoose α β : R) * c β) ↔
      (∀ α : σ →₀ ℕ,
        c α = ∑ β ∈ Finset.Iic α,
          (-1 : R) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : R) * t β) := by
  refine ⟨fun ht α ↦ ?_, fun hc α ↦ ?_⟩
  · simp_rw [ht]; exact (multiChoose_inversion_left c α).symm
  · simp_rw [hc]; exact (multiChoose_inversion_right t α).symm

end MultiIndexBinomialInversion

/-! ### Multi-index partial derivative operators -/

section MultiPDeriv

variable {σ R : Type*} [CommSemiring R]

/-- Relation between the multi-index partial derivative `MvPolynomial.multiPDeriv α` and the
multivariate Hasse derivative `MvPolynomial.hasseDeriv α`:
$\partial^\alpha = \alpha! \cdot D^\alpha$. -/
theorem multiPDeriv_eq_multiFactorial_smul_hasseDeriv (α : σ →₀ ℕ) :
    multiPDeriv (R := R) α = multiFactorial α • hasseDeriv α := by
  rw [MvPolynomial.multiPDeriv_def, multiFactorial_def]

/-- Explicit action of `MvPolynomial.multiPDeriv α` on any monomial `monomial β c` expressed via
`Finsupp.multiChoose` and `MvPolynomial.multiFactorial`. When `¬ α ≤ β`, the factor
`Finsupp.multiChoose β α` vanishes so the right-hand side is `0`. -/
theorem multiPDeriv_monomial_eq_multiChoose (α β : σ →₀ ℕ) (c : R) :
    multiPDeriv α (monomial β c) =
      monomial (β - α) (((Finsupp.multiChoose β α * multiFactorial α : ℕ) : R) * c) := by
  rw [multiPDeriv_eq_multiFactorial_smul_hasseDeriv, LinearMap.smul_apply,
    hasseDeriv_monomial, smul_monomial, nsmul_eq_mul, ← Finsupp.multiChoose_def,
    Nat.cast_mul, mul_comm (Finsupp.multiChoose β α : R) (multiFactorial α : R), mul_assoc]

/-- Action of `MvPolynomial.multiPDeriv α` on `monomial β c` vanishes whenever `¬ α ≤ β`. -/
theorem multiPDeriv_monomial_of_not_le {α β : σ →₀ ℕ} (h : ¬ α ≤ β) (c : R) :
    multiPDeriv α (monomial β c) = 0 := by
  rw [multiPDeriv_monomial_eq_multiChoose, Finsupp.multiChoose_eq_zero h, zero_mul,
    Nat.cast_zero, zero_mul, monomial_zero]

/-- Coefficient formula for `MvPolynomial.multiPDeriv α f` at exponent `m` in terms of
`Finsupp.multiChoose` and `MvPolynomial.multiFactorial`. -/
theorem coeff_multiPDeriv_eq_multiChoose (α m : σ →₀ ℕ) (f : MvPolynomial σ R) :
    (multiPDeriv α f).coeff m =
      ((Finsupp.multiChoose (m + α) α * multiFactorial α : ℕ) : R) * f.coeff (m + α) := by
  rw [multiPDeriv_eq_multiFactorial_smul_hasseDeriv, LinearMap.smul_apply, coeff_smul,
    hasseDeriv_coeff, nsmul_eq_mul, Nat.cast_mul,
    mul_comm (Finsupp.multiChoose (m + α) α : R) (multiFactorial α : R), mul_assoc]
  congr 3

/-- Every multi-index `α` with `MvPolynomial.multiPDeriv α f ≠ 0` lies in the finite union
`f.support.biUnion Finset.Iic`. -/
theorem support_multiPDeriv_subset [DecidableEq σ] (f : MvPolynomial σ R) :
    {α : σ →₀ ℕ | multiPDeriv α f ≠ 0} ⊆ (f.support.biUnion Finset.Iic : Set (σ →₀ ℕ)) := by
  intro α hα
  rw [Set.mem_ofPred_eq] at hα
  obtain ⟨m, hm⟩ : ∃ m, (multiPDeriv α f).coeff m ≠ 0 := by
    by_contra hAll; push Not at hAll
    exact hα (MvPolynomial.ext _ _ fun m ↦ by simp [hAll m])
  rw [coeff_multiPDeriv_eq_multiChoose] at hm
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨m + α, mem_support_iff.mpr (right_ne_zero_of_mul hm),
      Finset.mem_Iic.mpr le_add_self⟩)

/-- For every polynomial `f`, only finitely many multi-index partial derivatives
`MvPolynomial.multiPDeriv α f` are nonzero. -/
theorem finite_setOf_multiPDeriv_ne_zero (f : MvPolynomial σ R) :
    {α : σ →₀ ℕ | multiPDeriv α f ≠ 0}.Finite := by
  classical
  exact (Finset.finite_toSet (f.support.biUnion Finset.Iic)).subset (support_multiPDeriv_subset f)

theorem multiPDeriv_eq_zero_of_notMem_biUnion_Iic [DecidableEq σ] {f : MvPolynomial σ R}
    {α : σ →₀ ℕ} (h : α ∉ f.support.biUnion Finset.Iic) :
    multiPDeriv α f = 0 := by
  by_contra hne
  exact h (support_multiPDeriv_subset f hne)

end MultiPDeriv

/-! ### Multivariate polynomial Taylor formula and shifted monomial derivatives -/

section TaylorAndShiftedMonomial

/-- Action of `MvPolynomial.multiPDeriv α` on a real monomial `monomial β c` when `α ≤ β`,
expressed via the factorial quotient $\beta! / (\beta - \alpha)!$. -/
theorem multiPDeriv_monomial_div_of_le {σ : Type*} {α β : σ →₀ ℕ} (h : α ≤ β) (c : ℝ) :
    multiPDeriv α (monomial β c) =
      monomial (β - α) (((multiFactorial β : ℝ) / (multiFactorial (β - α) : ℝ)) * c) := by
  rw [multiPDeriv_monomial_eq_multiChoose]
  congr 2
  have hfac : (multiFactorial (β - α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero (β - α))
  rw [eq_div_iff hfac, ← Nat.cast_mul]
  exact_mod_cast Finsupp.multiChoose_mul_multiFactorial h

/-- Multivariate polynomial Taylor formula on `Fin n → ℝ` written as a finitely supported sum over
all multi-indices `α : Fin n →₀ ℕ`. -/
theorem eval_add_eq_finsum_multiPDeriv {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x z : Fin n → ℝ) :
    eval (x + z) p =
      ∑ᶠ α : Fin n →₀ ℕ,
        (eval x (multiPDeriv α p) / (multiFactorial α : ℝ)) * (∏ i : Fin n, z i ^ α i) := by
  rw [eval_add_eq_finsum_hasseDeriv]
  refine finsum_congr fun α ↦ ?_
  have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [multiPDeriv_eq_multiFactorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hfac, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Multivariate polynomial Taylor formula on `Fin n → ℝ` written as an explicit finite sum over
`p.support.biUnion Finset.Iic`. -/
theorem eval_add_eq_sum_multiPDeriv {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x z : Fin n → ℝ) :
    eval (x + z) p =
      ∑ α ∈ p.support.biUnion Finset.Iic,
        (eval x (multiPDeriv α p) / (multiFactorial α : ℝ)) * (∏ i : Fin n, z i ^ α i) := by
  rw [eval_add_eq_finsum_multiPDeriv]
  refine finsum_eq_sum_of_support_subset _ fun α hα ↦ ?_
  rw [Function.mem_support] at hα
  rw [Finset.mem_coe]
  by_contra hnot
  rw [multiPDeriv_eq_zero_of_notMem_biUnion_Iic hnot, map_zero, zero_div, zero_mul] at hα
  exact hα rfl

/-- Multivariate polynomial Taylor formula for points `x z : EuclideanSpace ℝ (Fin n)` as a
finitely supported sum over all multi-indices. -/
theorem eval_add_euclideanSpace_eq_finsum_multiPDeriv {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    eval (x + z) p =
      ∑ᶠ α : Fin n →₀ ℕ,
        (eval x (multiPDeriv α p) / (multiFactorial α : ℝ)) * (∏ i : Fin n, z i ^ α i) := by
  exact eval_add_eq_finsum_multiPDeriv p x z

/-- Multivariate polynomial Taylor formula for points `x z : EuclideanSpace ℝ (Fin n)` as a finite
sum over `p.support.biUnion Finset.Iic`. -/
theorem eval_add_euclideanSpace_eq_sum_multiPDeriv {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    eval (x + z) p =
      ∑ α ∈ p.support.biUnion Finset.Iic,
        (eval x (multiPDeriv α p) / (multiFactorial α : ℝ)) * (∏ i : Fin n, z i ^ α i) := by
  exact eval_add_eq_sum_multiPDeriv p x z

/-- Evaluating $\partial^\beta \prod_{i=1}^n (X_i - y_i)^{\alpha_i}$ at $y$ yields $\alpha!$ when
$\beta = \alpha$ and $0$ otherwise. -/
theorem eval_multiPDeriv_prod_X_sub_C_pow {n : ℕ} (y : Fin n → ℝ) (α β : Fin n →₀ ℕ) :
    eval y (multiPDeriv β (∏ i : Fin n, (X i - C (y i)) ^ α i)) =
      if β = α then (multiFactorial α : ℝ) else 0 := by
  set P : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (X i - C (y i)) ^ α i
  have htaylor : taylor y P = monomial α 1 := by
    simp only [P, map_prod, map_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [multiPDeriv_eq_multiFactorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul,
    ← coeff_taylor, htaylor, coeff_monomial]
  by_cases hβα : β = α
  · subst hβα; simp
  · rw [ite_eq_right (Ne.symm hβα), ite_eq_right hβα, mul_zero]

end TaylorAndShiftedMonomial

end Papers.arxiv_2602_00967
