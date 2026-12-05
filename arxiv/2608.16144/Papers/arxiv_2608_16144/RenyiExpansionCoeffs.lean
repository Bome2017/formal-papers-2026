module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.BulkTaylorSetup

import Papers.arxiv_2608_16144.GaussianMoments

/-!
# Cumulant-Polynomial Expansion Coefficients for the Finite-Order Rényi CLT

Defines the abstract cumulant-indexed bulk expansion coefficients `cumulantBulkExpansionCoeff` and
their formal logarithmic composition `cumulantLogExpansionCoeff` / `renyiLogExpansionCoeff`, and
proves multivariate polynomiality in the cumulants of $X$ (`thm:main` and Erratum 4 at Section 8.1
of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"*, `arXiv:2608.16144`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.cumulantBulkExpansionCoeff`,
  `Papers.arxiv_2608_16144.bulkExpansionCoeff_eq_cumulantBulkExpansionCoeff`,
  `Papers.arxiv_2608_16144.exists_mvPolynomial_cumulantBulkExpansionCoeff`: cumulant-indexed
  bulk expansion coefficients $b_j$ and polynomiality in the cumulants of $X$.
* `Papers.arxiv_2608_16144.cumulantLogExpansionCoeff`,
  `Papers.arxiv_2608_16144.renyiLogExpansionCoeff`,
  `Papers.arxiv_2608_16144.renyiLogExpansionCoeff_one`,
  `Papers.arxiv_2608_16144.renyiLogExpansionCoeff_two`,
  `Papers.arxiv_2608_16144.exists_mvPolynomial_cumulantLogExpansionCoeff`: formal logarithmic
  composition coefficients for $\log A_{n,\alpha}$ and polynomiality in the cumulants of $X$.

## Source correspondence

* Section 1.2 (`thm:main`, lines 240--245) and Section 8.1 (`ssec:sufficiency`, line 1930) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

* Section 8.1 (`Renyi_CLT.tex` line 1930 of `arXiv:2608.16144`): writes the unlogged bulk
  coefficients $b_j$ from `prop:bulk-expansion` (line 1656) inside
  $(\alpha - 1)^{-1} \sum_{j=1}^{\lfloor s/2 - 1 \rfloor} b_j n^{-j}$ after applying $\log$ to
  $A_{n,\alpha} = 1 + \sum_{j \ge 1} b_j n^{-j} + o(\cdots)$. Because
  $\log(1 + u) = u - u^2/2 + \cdots$, the $n^{-j}$ coefficients of $\log A_{n,\alpha}$ are given
  by the formal logarithmic composition `renyiLogExpansionCoeff` (agreeing with $b_1$ at $j = 1$
  and equal to $b_2 - b_1^2 / 2$ at $j = 2$), which remain polynomials in the cumulants of $X$ as
  stated in `thm:main` (lines 242--244).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Nat

namespace Papers.arxiv_2608_16144

/-- Cumulant-indexed `j`-th bulk Rényi expansion coefficient for an abstract cumulant sequence
`κ : ℕ → ℝ`. -/
def cumulantBulkExpansionCoeff (κ : ℕ → ℝ) (α : ℝ) (j : ℕ) : ℝ :=
  ∑ p : Nat.Partition (2 * j),
    (∏ i ∈ Finset.range p.parts.card, (α - (i : ℝ))) /
      (∏ r ∈ Finset.Icc 1 (2 * j), ((p.parts.count r).factorial : ℝ)) *
      ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (2 * j),
        (Polynomial.eval x (edgeworthPoly κ r)) ^ (p.parts.count r)) *
        stdGaussianPDF x

/-- Definitional unfolding of `cumulantBulkExpansionCoeff`. -/
theorem cumulantBulkExpansionCoeff_def (κ : ℕ → ℝ) (α : ℝ) (j : ℕ) :
    cumulantBulkExpansionCoeff κ α j = ∑ p : Nat.Partition (2 * j),
      (∏ i ∈ Finset.range p.parts.card, (α - (i : ℝ))) /
        (∏ r ∈ Finset.Icc 1 (2 * j), ((p.parts.count r).factorial : ℝ)) *
        ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (2 * j),
          (Polynomial.eval x (edgeworthPoly κ r)) ^ (p.parts.count r)) *
          stdGaussianPDF x := by rfl

/-- Measure-level `bulkExpansionCoeff μ α j` equals `cumulantBulkExpansionCoeff` evaluated at the
moment cumulants `measureMomentCumulant μ`. -/
theorem bulkExpansionCoeff_eq_cumulantBulkExpansionCoeff (μ : Measure ℝ) (α : ℝ) (j : ℕ) :
    bulkExpansionCoeff μ α j = cumulantBulkExpansionCoeff (measureMomentCumulant μ) α j := by
  rw [bulkExpansionCoeff_def, cumulantBulkExpansionCoeff_def]

@[simp] theorem cumulantBulkExpansionCoeff_zero (κ : ℕ → ℝ) (α : ℝ) :
    cumulantBulkExpansionCoeff κ α 0 = 1 := by
  rw [cumulantBulkExpansionCoeff_def, Nat.mul_zero, Fintype.sum_unique]
  simp only [Nat.Partition.partition_zero_parts, Multiset.card_zero, Finset.range_zero,
    Finset.prod_empty, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Multiset.count_zero, pow_zero,
    one_mul, div_one]
  simpa [stdGaussianPDF_def] using integral_gaussianPDFReal_eq_one 0 one_ne_zero

private def IsCumulantMvPoly (N : ℕ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin N) ℝ,
    ∀ κ : ℕ → ℝ, F κ = MvPolynomial.eval (fun i : Fin N ↦ κ i) P

private lemma isCumulantMvPoly_const (N : ℕ) (c : ℝ) : IsCumulantMvPoly N (fun _ ↦ c) :=
  ⟨MvPolynomial.C c, fun _ ↦ by simp⟩

private lemma isCumulantMvPoly_coord {N m : ℕ} (hm : m < N) :
    IsCumulantMvPoly N (fun κ ↦ κ m) :=
  ⟨MvPolynomial.X ⟨m, hm⟩, fun _ ↦ by simp⟩

private lemma IsCumulantMvPoly.mono {N M : ℕ} (hNM : N ≤ M) {F : (ℕ → ℝ) → ℝ}
    (hF : IsCumulantMvPoly N F) : IsCumulantMvPoly M F := by
  rcases hF with ⟨P, hP⟩
  refine ⟨MvPolynomial.rename (Fin.castLE hNM) P, fun κ ↦ ?_⟩
  rw [hP κ, MvPolynomial.eval_rename]; rfl

private lemma IsCumulantMvPoly.add {N : ℕ} {F G : (ℕ → ℝ) → ℝ}
    (hF : IsCumulantMvPoly N F) (hG : IsCumulantMvPoly N G) :
    IsCumulantMvPoly N (fun κ ↦ F κ + G κ) := by
  rcases hF with ⟨P, hP⟩; rcases hG with ⟨Q, hQ⟩; exact ⟨P + Q, fun κ ↦ by simp [hP κ, hQ κ]⟩

private lemma IsCumulantMvPoly.mul {N : ℕ} {F G : (ℕ → ℝ) → ℝ}
    (hF : IsCumulantMvPoly N F) (hG : IsCumulantMvPoly N G) :
    IsCumulantMvPoly N (fun κ ↦ F κ * G κ) := by
  rcases hF with ⟨P, hP⟩; rcases hG with ⟨Q, hQ⟩; exact ⟨P * Q, fun κ ↦ by simp [hP κ, hQ κ]⟩

private lemma IsCumulantMvPoly.pow {N : ℕ} {F : (ℕ → ℝ) → ℝ}
    (hF : IsCumulantMvPoly N F) (m : ℕ) : IsCumulantMvPoly N (fun κ ↦ F κ ^ m) := by
  rcases hF with ⟨P, hP⟩; exact ⟨P ^ m, fun κ ↦ by simp [hP κ]⟩

private lemma isCumulantMvPoly_sum {ι : Type*} (s : Finset ι) {N : ℕ}
    {F : ι → (ℕ → ℝ) → ℝ} (hF : ∀ i ∈ s, IsCumulantMvPoly N (F i)) :
    IsCumulantMvPoly N (fun κ ↦ ∑ i ∈ s, F i κ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCumulantMvPoly_const N 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma isCumulantMvPoly_prod {ι : Type*} (s : Finset ι) {N : ℕ}
    {F : ι → (ℕ → ℝ) → ℝ} (hF : ∀ i ∈ s, IsCumulantMvPoly N (F i)) :
    IsCumulantMvPoly N (fun κ ↦ ∏ i ∈ s, F i κ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCumulantMvPoly_const N 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private def IsCumulantPolyFamily (N D : ℕ) (Q : (ℕ → ℝ) → Polynomial ℝ) : Prop :=
  (∀ κ : ℕ → ℝ, (Q κ).natDegree ≤ D) ∧
    ∀ d : ℕ, IsCumulantMvPoly N (fun κ ↦ (Q κ).coeff d)

private lemma isCumulantPolyFamily_C_mul {N : ℕ} {c : (ℕ → ℝ) → ℝ}
    (hc : IsCumulantMvPoly N c) (P : Polynomial ℝ) :
    IsCumulantPolyFamily N P.natDegree (fun κ ↦ Polynomial.C (c κ) * P) := by
  refine ⟨fun κ ↦ Polynomial.natDegree_C_mul_le (c κ) P, fun d ↦ ?_⟩
  simp_rw [Polynomial.coeff_C_mul]
  exact hc.mul (isCumulantMvPoly_const N (P.coeff d))

private lemma isCumulantPolyFamily_sum {ι : Type*} (s : Finset ι) {N D : ℕ}
    {Q : ι → (ℕ → ℝ) → Polynomial ℝ}
    (hQ : ∀ i ∈ s, IsCumulantPolyFamily N D (Q i)) :
    IsCumulantPolyFamily N D (fun κ ↦ ∑ i ∈ s, Q i κ) := by
  refine ⟨fun κ ↦ Polynomial.natDegree_sum_le_of_forall_le s _ fun i hi ↦ (hQ i hi).1 κ,
    fun d ↦ ?_⟩
  simp_rw [Polynomial.finsetSum_coeff]
  exact isCumulantMvPoly_sum s fun i hi ↦ (hQ i hi).2 d

private lemma IsCumulantPolyFamily.mul {N D₁ D₂ : ℕ} {Q₁ Q₂ : (ℕ → ℝ) → Polynomial ℝ}
    (h₁ : IsCumulantPolyFamily N D₁ Q₁) (h₂ : IsCumulantPolyFamily N D₂ Q₂) :
    IsCumulantPolyFamily N (D₁ + D₂) (fun κ ↦ Q₁ κ * Q₂ κ) := by
  refine ⟨fun κ ↦ Polynomial.natDegree_mul_le.trans (Nat.add_le_add (h₁.1 κ) (h₂.1 κ)),
    fun d ↦ ?_⟩
  simp_rw [Polynomial.coeff_mul]
  exact isCumulantMvPoly_sum (Finset.antidiagonal d) fun ab _ ↦ (h₁.2 ab.1).mul (h₂.2 ab.2)

private lemma IsCumulantPolyFamily.pow {N D : ℕ} {Q : (ℕ → ℝ) → Polynomial ℝ}
    (hQ : IsCumulantPolyFamily N D Q) (m : ℕ) :
    IsCumulantPolyFamily N (m * D) (fun κ ↦ Q κ ^ m) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    exact ⟨fun _ ↦ by simp, fun d ↦ isCumulantMvPoly_const N ((1 : Polynomial ℝ).coeff d)⟩
  | succ m ih => rw [Nat.succ_mul]; simpa only [pow_succ] using ih.mul hQ

private lemma isCumulantPolyFamily_prod {ι : Type*} (s : Finset ι) {N : ℕ}
    {D : ι → ℕ} {Q : ι → (ℕ → ℝ) → Polynomial ℝ}
    (hQ : ∀ i ∈ s, IsCumulantPolyFamily N (D i) (Q i)) :
    IsCumulantPolyFamily N (∑ i ∈ s, D i) (fun κ ↦ ∏ i ∈ s, Q i κ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact ⟨fun _ ↦ by simp, fun d ↦ isCumulantMvPoly_const N ((1 : Polynomial ℝ).coeff d)⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; simp_rw [Finset.prod_insert ha]
    exact (hQ a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi))

private lemma isCumulantPolyFamily_edgeworthPoly {N r : ℕ} (hr : r + 2 < N) :
    IsCumulantPolyFamily N (3 * r) (fun κ ↦ edgeworthPoly κ r) := by
  refine ⟨fun κ ↦ natDegree_edgeworthPoly_le κ r, fun d ↦ ?_⟩
  have hrew : (fun κ : ℕ → ℝ ↦ (edgeworthPoly κ r).coeff d) = fun κ ↦
      (∑ p : Nat.Partition r,
        Polynomial.C (∏ m ∈ Finset.Icc 1 r, ((p.parts.count m).factorial : ℝ)⁻¹ *
            (κ (m + 2) / ((m + 2).factorial : ℝ)) ^ p.parts.count m) *
          (Polynomial.hermite (r + 2 * p.parts.card)).map (Int.castRingHom ℝ)).coeff d := by
    ext κ; rw [edgeworthPoly_eq_sum_partition]
  rw [hrew]; simp_rw [Polynomial.finsetSum_coeff]
  refine isCumulantMvPoly_sum Finset.univ fun p _ ↦ ?_
  have hc : IsCumulantMvPoly N (fun κ ↦ ∏ m ∈ Finset.Icc 1 r,
      ((p.parts.count m).factorial : ℝ)⁻¹ *
        (κ (m + 2) / ((m + 2).factorial : ℝ)) ^ p.parts.count m) := by
    refine isCumulantMvPoly_prod (Finset.Icc 1 r) fun m hm ↦ ?_
    have hm_lt : m + 2 < N := by have := (Finset.mem_Icc.mp hm).2; omega
    have hdiv : IsCumulantMvPoly N (fun κ ↦ κ (m + 2) / ((m + 2).factorial : ℝ)) := by
      simpa [div_eq_mul_inv] using (isCumulantMvPoly_coord hm_lt).mul
        (isCumulantMvPoly_const N (((m + 2).factorial : ℝ)⁻¹))
    exact (isCumulantMvPoly_const N _).mul (hdiv.pow (p.parts.count m))
  exact (isCumulantPolyFamily_C_mul hc _).2 d

/-- Every bulk expansion coefficient `cumulantBulkExpansionCoeff κ α j` is a multivariate
polynomial in the cumulants `κ 0, …, κ (2 * j + 2)`. -/
theorem exists_mvPolynomial_cumulantBulkExpansionCoeff (α : ℝ) (j : ℕ) :
    ∃ P : MvPolynomial (Fin (2 * j + 3)) ℝ, ∀ κ : ℕ → ℝ,
      cumulantBulkExpansionCoeff κ α j =
        MvPolynomial.eval (fun i : Fin (2 * j + 3) ↦ κ i) P := by
  change IsCumulantMvPoly (2 * j + 3) (fun κ ↦ cumulantBulkExpansionCoeff κ α j)
  simp_rw [cumulantBulkExpansionCoeff_def]
  refine isCumulantMvPoly_sum Finset.univ fun p _ ↦ (isCumulantMvPoly_const _ _).mul ?_
  let Q : (ℕ → ℝ) → Polynomial ℝ := fun κ ↦
    ∏ r ∈ Finset.Icc 1 (2 * j), edgeworthPoly κ r ^ p.parts.count r
  let D : ℕ := ∑ r ∈ Finset.Icc 1 (2 * j), p.parts.count r * (3 * r)
  have hQ : IsCumulantPolyFamily (2 * j + 3) D Q := by
    refine isCumulantPolyFamily_prod (Finset.Icc 1 (2 * j)) fun r hr ↦ ?_
    have hr_lt : r + 2 < 2 * j + 3 := by have := (Finset.mem_Icc.mp hr).2; omega
    exact (isCumulantPolyFamily_edgeworthPoly hr_lt).pow (p.parts.count r)
  have hint_pow : ∀ d : ℕ, Integrable (fun x : ℝ ↦ x ^ d * stdGaussianPDF x) := fun d ↦ by
    simpa using integrable_eval_mul_stdGaussianPDF (Polynomial.X ^ d)
  have hint_eq : ∀ κ : ℕ → ℝ,
      (∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (2 * j),
          (Polynomial.eval x (edgeworthPoly κ r)) ^ (p.parts.count r)) * stdGaussianPDF x) =
        ∑ d ∈ Finset.range (D + 1), (Q κ).coeff d * ∫ x : ℝ, x ^ d * stdGaussianPDF x := by
    intro κ
    have heval : ∀ x : ℝ, (∏ r ∈ Finset.Icc 1 (2 * j),
        (Polynomial.eval x (edgeworthPoly κ r)) ^ (p.parts.count r)) =
        ∑ d ∈ Finset.range (D + 1), (Q κ).coeff d * x ^ d := fun x ↦ by
      have h1 : (∏ r ∈ Finset.Icc 1 (2 * j),
          (Polynomial.eval x (edgeworthPoly κ r)) ^ (p.parts.count r)) = (Q κ).eval x := by
        dsimp only [Q]; simp [Polynomial.eval_prod, Polynomial.eval_pow]
      rw [h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQ.1 κ))]
    simp_rw [heval, Finset.sum_mul]
    rw [integral_finsetSum _ fun d _ ↦ by
      simpa only [mul_assoc] using (hint_pow d).const_mul ((Q κ).coeff d)]
    exact Finset.sum_congr rfl fun d _ ↦ by
      simpa only [mul_assoc] using integral_const_mul ((Q κ).coeff d) _
  simp_rw [hint_eq]
  exact isCumulantMvPoly_sum (Finset.range (D + 1)) fun d _ ↦
    (hQ.2 d).mul (isCumulantMvPoly_const _ _)

/-- Cumulant-indexed `j`-th logarithmic expansion coefficient obtained by composing
`log (1 + u) = ∑_{m ≥ 1} (-1)^(m - 1) / m * u ^ m` with `∑_{r ≥ 1} b_r X ^ r`. -/
def cumulantLogExpansionCoeff (κ : ℕ → ℝ) (α : ℝ) (j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 j, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) *
    (∑ r ∈ Finset.Icc 1 j,
      Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r) ^ m).coeff j

/-- Definitional unfolding of `cumulantLogExpansionCoeff`. -/
theorem cumulantLogExpansionCoeff_def (κ : ℕ → ℝ) (α : ℝ) (j : ℕ) :
    cumulantLogExpansionCoeff κ α j =
      (∑ m ∈ Finset.Icc 1 j, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) *
        (∑ r ∈ Finset.Icc 1 j,
          Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r) ^ m).coeff j := by
  rfl

@[simp] theorem cumulantLogExpansionCoeff_zero (κ : ℕ → ℝ) (α : ℝ) :
    cumulantLogExpansionCoeff κ α 0 = 0 := by
  simp [cumulantLogExpansionCoeff_def]

/-- `j`-th Rényi divergence asymptotic expansion coefficient for a measure `μ`, defined via
`cumulantLogExpansionCoeff` at `measureMomentCumulant μ`. -/
def renyiLogExpansionCoeff (μ : Measure ℝ) (α : ℝ) (j : ℕ) : ℝ :=
  cumulantLogExpansionCoeff (measureMomentCumulant μ) α j

/-- Definitional unfolding of `renyiLogExpansionCoeff`. -/
theorem renyiLogExpansionCoeff_def (μ : Measure ℝ) (α : ℝ) (j : ℕ) :
    renyiLogExpansionCoeff μ α j = cumulantLogExpansionCoeff (measureMomentCumulant μ) α j := by
  rfl

@[simp] theorem renyiLogExpansionCoeff_zero (μ : Measure ℝ) (α : ℝ) :
    renyiLogExpansionCoeff μ α 0 = 0 := by
  simp [renyiLogExpansionCoeff_def]

/-- First logarithmic Rényi expansion coefficient: `c_1 = b_1`. -/
theorem renyiLogExpansionCoeff_one (μ : Measure ℝ) (α : ℝ) :
    renyiLogExpansionCoeff μ α 1 = bulkExpansionCoeff μ α 1 := by
  rw [renyiLogExpansionCoeff_def, cumulantLogExpansionCoeff_def,
    bulkExpansionCoeff_eq_cumulantBulkExpansionCoeff]
  simp

/-- Second logarithmic Rényi expansion coefficient: `c_2 = b_2 - b_1 ^ 2 / 2`. -/
theorem renyiLogExpansionCoeff_two (μ : Measure ℝ) (α : ℝ) :
    renyiLogExpansionCoeff μ α 2 =
      bulkExpansionCoeff μ α 2 - (bulkExpansionCoeff μ α 1) ^ 2 / 2 := by
  rw [renyiLogExpansionCoeff_def, cumulantLogExpansionCoeff_def,
    bulkExpansionCoeff_eq_cumulantBulkExpansionCoeff,
    bulkExpansionCoeff_eq_cumulantBulkExpansionCoeff]
  have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  set b₁ := cumulantBulkExpansionCoeff (measureMomentCumulant μ) α 1
  set b₂ := cumulantBulkExpansionCoeff (measureMomentCumulant μ) α 2
  have hExpand : Polynomial.C ((-1 : ℝ) ^ (1 - 1) / ((1 : ℕ) : ℝ)) *
        (Polynomial.C b₁ * Polynomial.X ^ 1 + Polynomial.C b₂ * Polynomial.X ^ 2) ^ 1 +
      Polynomial.C ((-1 : ℝ) ^ (2 - 1) / ((2 : ℕ) : ℝ)) *
        (Polynomial.C b₁ * Polynomial.X ^ 1 + Polynomial.C b₂ * Polynomial.X ^ 2) ^ 2 =
      Polynomial.C b₁ * Polynomial.X +
        Polynomial.C (b₂ - b₁ ^ 2 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (-b₁ * b₂) * Polynomial.X ^ 3 +
        Polynomial.C (-(b₂ ^ 2 / 2)) * Polynomial.X ^ 4 := by
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, map_one, one_mul, pow_one,
      show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_ofNat]
    have hhalf : Polynomial.C ((-1 : ℝ) / 2) = -Polynomial.C (1 / 2 : ℝ) := by
      rw [← map_neg]; norm_num
    have hb1sq : Polynomial.C (b₁ ^ 2 / 2) = Polynomial.C b₁ ^ 2 * Polynomial.C (1 / 2 : ℝ) := by
      rw [← map_pow, ← map_mul, div_eq_mul_one_div]
    have hb2sq : Polynomial.C (b₂ ^ 2 / 2) = Polynomial.C b₂ ^ 2 * Polynomial.C (1 / 2 : ℝ) := by
      rw [← map_pow, ← map_mul, div_eq_mul_one_div]
    have h2 : Polynomial.C (1 / 2 : ℝ) * 2 = (1 : Polynomial ℝ) := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (Polynomial.C_ofNat 2).symm,
        ← map_mul]; norm_num
    rw [hhalf, map_sub, map_neg, hb1sq, hb2sq, map_mul, map_neg]
    linear_combination -(Polynomial.C b₁ * Polynomial.C b₂ * Polynomial.X ^ 3) * h2
  rw [hExpand]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
  norm_num

/-- Every logarithmic Rényi expansion coefficient `cumulantLogExpansionCoeff κ α j` is a
multivariate polynomial in the cumulants `κ 0, …, κ (2 * j + 2)`. -/
theorem exists_mvPolynomial_cumulantLogExpansionCoeff (α : ℝ) (j : ℕ) :
    ∃ Q : MvPolynomial (Fin (2 * j + 3)) ℝ, ∀ κ : ℕ → ℝ,
      cumulantLogExpansionCoeff κ α j =
        MvPolynomial.eval (fun i : Fin (2 * j + 3) ↦ κ i) Q := by
  change IsCumulantMvPoly (2 * j + 3) (fun κ ↦ cumulantLogExpansionCoeff κ α j)
  simp_rw [cumulantLogExpansionCoeff_def]
  let B : (ℕ → ℝ) → Polynomial ℝ := fun κ ↦
    ∑ r ∈ Finset.Icc 1 j, Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r
  have hB : IsCumulantPolyFamily (2 * j + 3) j B := by
    refine isCumulantPolyFamily_sum (Finset.Icc 1 j) fun r hr ↦ ?_
    have hr_le : 2 * r + 3 ≤ 2 * j + 3 := by have := (Finset.mem_Icc.mp hr).2; omega
    have hcoeff : IsCumulantMvPoly (2 * j + 3) (fun κ ↦ cumulantBulkExpansionCoeff κ α r) :=
      IsCumulantMvPoly.mono hr_le (exists_mvPolynomial_cumulantBulkExpansionCoeff α r)
    have hfam := isCumulantPolyFamily_C_mul hcoeff (Polynomial.X ^ r : Polynomial ℝ)
    exact ⟨fun κ ↦ (hfam.1 κ).trans (by simp [(Finset.mem_Icc.mp hr).2]), hfam.2⟩
  simp_rw [Polynomial.finsetSum_coeff]
  refine isCumulantMvPoly_sum (Finset.Icc 1 j) fun m _ ↦ ?_
  simp_rw [Polynomial.coeff_C_mul]
  exact (isCumulantMvPoly_const _ _).mul ((hB.pow m).2 j)

end Papers.arxiv_2608_16144
