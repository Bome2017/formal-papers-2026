module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Primal and Dual Objects for the Largest Average Submatrix Problem

Combinatorial, algebraic, and probabilistic definitions and exact discrete-Lagrangian duality
identities for the Largest Average Submatrix Problem (LASP) and its plain and lifted Random Duality
Theory (RDT) upper bounds.

## Main declarations

- **Combinatorial largest average submatrix (`Papers.arxiv_2609_18312`)**: `submatrixAvg`,
  `submatrixAvg_def`, `maxAvgSubmatrix`, `maxAvgSubmatrix_def`,
  `powersetCard_product_nonempty`, `maxAvgSubmatrix_eq_sup'`,
  `submatrixAvg_le_maxAvgSubmatrix`, `maxAvgSubmatrix_full`,
  `maxAvgSubmatrix_two_by_two_benchmark`, `IsMaxAvgSubmatrixPair`,
  `isMaxAvgSubmatrixPair_iff`, `exists_isMaxAvgSubmatrixPair`,
  `IsMaxAvgSubmatrixPair.submatrixAvg_eq`.
- **Indicator-sphere representation (`Papers.arxiv_2609_18312`)**:
  `submatrixUnitSphere`, `submatrixUnitSphere_def`,
  `mem_submatrixUnitSphere_iff`, `submatrixUnitSphere_eq_sum`,
  `submatrixIndicatorVec`, `submatrixIndicatorVec_def`,
  `submatrixIndicatorVec_apply`,
  `submatrixIndicatorVec_mem_submatrixUnitSphere`,
  `submatrixIndicatorVec_filter_ne_zero`,
  `card_filter_ne_zero_of_mem_submatrixUnitSphere`,
  `submatrixIndicatorVec_mem_submatrixUnitSphere_iff`,
  `submatrixUnitSphere_eq_image_powersetCard`,
  `finite_submatrixUnitSphere`, `nonempty_submatrixUnitSphere`,
  `inner_toEuclideanLin_eq_dotProduct`,
  `inner_toEuclideanLin_eq_sum`, `IsMaxAvgSubmatrixVecPair`,
  `isMaxAvgSubmatrixVecPair_iff`,
  `isMaxAvgSubmatrixVecPair_submatrixIndicatorVec_iff`,
  `isMaxAvgSubmatrixVecPair_iff_exists_isMaxAvgSubmatrixPair`,
  `exists_isMaxAvgSubmatrixVecPair`,
  `IsMaxAvgSubmatrixVecPair.inner_eq`,
  `maxAvgSubmatrix_eq_sSup_submatrixUnitSphere`.
- **Discrete-Lagrangian duality (`Papers.arxiv_2609_18312`)**: `submatrixMaxLinear`,
  `submatrixMaxLinear_def`,
  `submatrixMaxLinear_eq_sup'_powersetCard`,
  `submatrixMaxLinear_neg_le`,
  `bddBelow_range_submatrixLagrangian`,
  `submatrixLagrangian_neg_sort_eq`,
  `exists_eq_submatrixMaxLinear_neg`,
  `submatrixMaxLinear_neg_eq_sInf`,
  `submatrixMaxLinear_le_neg_min`,
  `submatrixMaxLinear_eq_sInf_neg_min`,
  `submatrixMaxLinear_le_posPart`,
  `submatrixMaxLinear_eq_sInf_posPart`.
- **Plain and lifted random duals (`Papers.arxiv_2609_18312`)**: `plainRandomDual`,
  `plainRandomDual_def`, `plainRandomDual_eq_add`,
  `plainRandomDual_neg_eq_sInf_add`, `liftedRandomDualObj`,
  `liftedRandomDualObj_def`, `liftedRandomDual`,
  `liftedRandomDual_def`, `continuous_submatrixMaxLinear`,
  `abs_submatrixMaxLinear_le`,
  `integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal`,
  `integral_exp_mul_submatrixMaxLinear_pi_gaussianReal_pos`.

## Source correspondence

Mihailo Stojnic, *RDT based upper bounds on the largest average submatrix values*,
`arXiv:2609.18312v1`:
- `\label{eq:kronrep1}`, `\label{eq:kronrep1a1}`: `submatrixAvg`, `maxAvgSubmatrix`,
  `IsMaxAvgSubmatrixPair`.
- `\label{eq:amat0a1}`: `submatrixUnitSphere`,
  `submatrixUnitSphere_eq_sum`, `submatrixIndicatorVec`.
- `\label{eq:algb1}`, `\label{eq:algb2}`: `IsMaxAvgSubmatrixVecPair`,
  `maxAvgSubmatrix_eq_sSup_submatrixUnitSphere`,
  `isMaxAvgSubmatrixVecPair_submatrixIndicatorVec_iff`.
- `\label{eq:thm1eq1}`: `plainRandomDual`.
- `\label{eq:hrd2}`–`\label{eq:hrd4}`, `\label{eq:hlrd1}`: `submatrixMaxLinear`,
  `submatrixMaxLinear_neg_eq_sInf` (under $h \mapsto -h$ prior to
  `\label{eq:hrd2}`), `submatrixMaxLinear_eq_sInf_neg_min`,
  `submatrixMaxLinear_eq_sInf_posPart`,
  `plainRandomDual_neg_eq_sInf_add`.
- `\label{eq:thm4eq1}`: `liftedRandomDualObj`,
  `liftedRandomDual`.

## Formalization Notes
None.
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### 1. Combinatorial Largest Average Submatrix -/

namespace Papers.arxiv_2609_18312

open Matrix ProbabilityTheory

/-- Average of $A \in \mathbb{R}^{m \times n}$ over row set $I_1$ and column set $I_2$, defined as
$(|I_1| \cdot |I_2|)^{-1} \sum_{i \in I_1, j \in I_2} A_{i j}$. -/
noncomputable def submatrixAvg {m n : ℕ} (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((I₁.card : ℝ) * (I₂.card : ℝ))⁻¹ * ∑ i ∈ I₁, ∑ j ∈ I₂, A i j
theorem submatrixAvg_def {m n : ℕ} (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    submatrixAvg I₁ I₂ A = ((I₁.card : ℝ) * (I₂.card : ℝ))⁻¹ * ∑ i ∈ I₁, ∑ j ∈ I₂, A i j := by rfl

/-- Maximum average of a $k_1 \times k_2$ submatrix of $A \in \mathbb{R}^{m \times n}$ ($0$ if
$k_1 > m$ or $k_2 > n$). -/
noncomputable def maxAvgSubmatrix {m n : ℕ} (k₁ k₂ : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
    (Finset.univ : Finset (Fin n)).powersetCard k₂
  if hne : P.Nonempty then
    ((k₁ : ℝ) * (k₂ : ℝ))⁻¹ * P.sup' hne (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A i j)
  else 0
theorem maxAvgSubmatrix_def {m n : ℕ} (k₁ k₂ : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    maxAvgSubmatrix k₁ k₂ A =
      let P := (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard k₂
      if hne : P.Nonempty then
        ((k₁ : ℝ) * (k₂ : ℝ))⁻¹ * P.sup' hne (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A i j)
      else 0 := by rfl

/-- When $k_1 \le m$ and $k_2 \le n$, the family of $k_1 \times k_2$ index pairs is nonempty. -/
theorem powersetCard_product_nonempty {m n k₁ k₂ : ℕ} (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ n) :
    ((Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂).Nonempty :=
  (Finset.powersetCard_nonempty.mpr (by simpa using hk₁)).product
    (Finset.powersetCard_nonempty.mpr (by simpa using hk₂))

/-- When $k_1 \le m$ and $k_2 \le n$, `maxAvgSubmatrix` equals $(k_1 k_2)^{-1}$ times the
finite supremum of $\sum_{i \in I_1, j \in I_2} A_{i j}$ over $|I_1| = k_1$ and $|I_2| = k_2$. -/
theorem maxAvgSubmatrix_eq_sup' {m n k₁ k₂ : ℕ} (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) : maxAvgSubmatrix k₁ k₂ A = ((k₁ : ℝ) * (k₂ : ℝ))⁻¹ *
      ((Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard k₂).sup'
        (powersetCard_product_nonempty hk₁ hk₂) (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A i j) := by
  simp only [maxAvgSubmatrix_def, powersetCard_product_nonempty hk₁ hk₂, ↓reduceDIte]

/-- Every $k_1 \times k_2$ submatrix average ($1 \le k_1, k_2$) is at most
`maxAvgSubmatrix k₁ k₂ A`. -/
theorem submatrixAvg_le_maxAvgSubmatrix {m n k₁ k₂ : ℕ} {I₁ : Finset (Fin m)} {I₂ : Finset (Fin n)}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hI₁ : I₁.card = k₁) (hI₂ : I₂.card = k₂)
    (A : Matrix (Fin m) (Fin n) ℝ) : submatrixAvg I₁ I₂ A ≤ maxAvgSubmatrix k₁ k₂ A := by
  have hk₁m : k₁ ≤ m := hI₁ ▸ I₁.card_le_univ.trans_eq (Fintype.card_fin m)
  have hk₂n : k₂ ≤ n := hI₂ ▸ I₂.card_le_univ.trans_eq (Fintype.card_fin n)
  rw [submatrixAvg_def, hI₁, hI₂, maxAvgSubmatrix_eq_sup' hk₁m hk₂n]
  have hmem : (I₁, I₂) ∈ (Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂ :=
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₁⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₂⟩⟩
  have hpos : 0 < (k₁ : ℝ) * (k₂ : ℝ) := mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun p : Finset (Fin m) × Finset (Fin n) ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A i j) hmem)
    (inv_pos.mpr hpos).le

/-- For $k_1 = m$ and $k_2 = n$, `maxAvgSubmatrix` equals the full-matrix average. -/
theorem maxAvgSubmatrix_full {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxAvgSubmatrix m n A = submatrixAvg Finset.univ Finset.univ A := by
  rw [maxAvgSubmatrix_eq_sup' le_rfl le_rfl, submatrixAvg_def]
  have hpm : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  have hpn : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [hpm, hpn]

/-- Predicate that $(I_1, I_2)$ is a $k_1 \times k_2$ index pair maximizing the entry sum of $A$. -/
def IsMaxAvgSubmatrixPair {m n : ℕ} (k₁ k₂ : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)) : Prop :=
  I₁.card = k₁ ∧ I₂.card = k₂ ∧ ∀ (J₁ : Finset (Fin m)) (J₂ : Finset (Fin n)),
    J₁.card = k₁ → J₂.card = k₂ → ∑ i ∈ J₁, ∑ j ∈ J₂, A i j ≤ ∑ i ∈ I₁, ∑ j ∈ I₂, A i j
@[simp, grind =]
theorem isMaxAvgSubmatrixPair_iff {m n k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {I₁ : Finset (Fin m)} {I₂ : Finset (Fin n)} : IsMaxAvgSubmatrixPair k₁ k₂ A I₁ I₂ ↔
      I₁.card = k₁ ∧ I₂.card = k₂ ∧ ∀ (J₁ : Finset (Fin m)) (J₂ : Finset (Fin n)),
        J₁.card = k₁ → J₂.card = k₂ → ∑ i ∈ J₁, ∑ j ∈ J₂, A i j ≤ ∑ i ∈ I₁, ∑ j ∈ I₂, A i j := by
  rfl

/-- Existence of a maximizing $k_1 \times k_2$ submatrix pair when $k_1 \le m$ and $k_2 \le n$. -/
theorem exists_isMaxAvgSubmatrixPair {m n k₁ k₂ : ℕ} (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)), IsMaxAvgSubmatrixPair k₁ k₂ A I₁ I₂ := by
  obtain ⟨⟨I₁, I₂⟩, hmem, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂)
    (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, A i j) (powersetCard_product_nonempty hk₁ hk₂)
  rcases Finset.mem_product.mp hmem with ⟨hI₁, hI₂⟩
  exact ⟨I₁, I₂, (Finset.mem_powersetCard.mp hI₁).2, (Finset.mem_powersetCard.mp hI₂).2,
    fun J₁ J₂ hJ₁ hJ₂ ↦ hmax (J₁, J₂) (Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ₁⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ₂⟩⟩)⟩

/-- Any maximizing $k_1 \times k_2$ pair ($1 \le k_1, k_2$) achieves `maxAvgSubmatrix k₁ k₂ A`. -/
theorem IsMaxAvgSubmatrixPair.submatrixAvg_eq {m n k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {I₁ : Finset (Fin m)} {I₂ : Finset (Fin n)}
    (h : IsMaxAvgSubmatrixPair k₁ k₂ A I₁ I₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    submatrixAvg I₁ I₂ A = maxAvgSubmatrix k₁ k₂ A := by
  refine le_antisymm (submatrixAvg_le_maxAvgSubmatrix hk₁ hk₂ h.1 h.2.1 A) ?_
  have hk₁m : k₁ ≤ m := h.1 ▸ I₁.card_le_univ.trans_eq (Fintype.card_fin m)
  have hk₂n : k₂ ≤ n := h.2.1 ▸ I₂.card_le_univ.trans_eq (Fintype.card_fin n)
  rw [maxAvgSubmatrix_eq_sup' hk₁m hk₂n, submatrixAvg_def, h.1, h.2.1]
  have hpos : 0 < (k₁ : ℝ) * (k₂ : ℝ) := mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun p hp ↦ ?_) (inv_pos.mpr hpos).le
  rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
  exact h.2.2 p.1 p.2 (Finset.mem_powersetCard.mp hp₁).2 (Finset.mem_powersetCard.mp hp₂).2

/-- Concrete evaluation check on $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$: its largest
$1 \times 1$ submatrix average is $4$ and its largest $1 \times 2$ submatrix average is $7 / 2$. -/
theorem maxAvgSubmatrix_two_by_two_benchmark :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ((2 * i.val + j.val + 1 : ℕ) : ℝ);
    maxAvgSubmatrix 1 1 A = 4 ∧ maxAvgSubmatrix 1 2 A = 7 / 2 := by
  intro A
  have hpair11 : IsMaxAvgSubmatrixPair 1 1 A {1} {1} := ⟨by simp, by simp, fun J₁ J₂ hJ₁ hJ₂ ↦ by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ₁; obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ₂
    fin_cases i <;> fin_cases j <;> norm_num [A]⟩
  have hpair12 : IsMaxAvgSubmatrixPair 1 2 A {1} Finset.univ :=
    ⟨by simp, by simp, fun J₁ J₂ hJ₁ hJ₂ ↦ by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ₁
      have hJ₂_eq : J₂ = Finset.univ := Finset.eq_univ_of_card J₂ (by simpa using hJ₂)
      subst hJ₂_eq; fin_cases i <;> norm_num [A, Fin.sum_univ_two]⟩
  exact ⟨by rw [← hpair11.submatrixAvg_eq le_rfl le_rfl, submatrixAvg_def]; norm_num [A],
    by rw [← hpair12.submatrixAvg_eq le_rfl (by omega), submatrixAvg_def];
       norm_num [A, Fin.sum_univ_two]⟩
/-! ### 2. Algebraic Indicator-Sphere Representation -/

private lemma one_div_sqrt_mul_self {x : ℝ} (hx : 0 < x) : (1 / √x) * (1 / √x) = x⁻¹ := by
  have hne : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc (1 / √x) * (1 / √x) = (√x * √x)⁻¹ := by field_simp
    _ = x⁻¹ := by rw [Real.mul_self_sqrt hx.le]

private lemma csSup_image_eq_of_mem_max {α : Type*} {s : Set α} {f : α → ℝ} (hfin : s.Finite)
    {x₀ : α} (hx₀ : x₀ ∈ s) (hmax : ∀ x ∈ s, f x ≤ f x₀) : sSup (f '' s) = f x₀ :=
  le_antisymm (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx))
    (le_csSup (hfin.image f).bddAbove ⟨x₀, hx₀, rfl⟩)

/-- Discrete subset of the unit sphere in $\mathbb{R}^n$ with entries in $\{0, 1 / \sqrt{k}\}$. -/
def submatrixUnitSphere (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∀ i : Fin n, x i = 0 ∨ x i = 1 / √(k : ℝ)}
theorem submatrixUnitSphere_def (n k : ℕ) :
    submatrixUnitSphere n k = {x | ‖x‖ = 1 ∧ ∀ i : Fin n, x i = 0 ∨ x i = 1 / √(k : ℝ)} := by rfl
@[simp, grind =]
theorem mem_submatrixUnitSphere_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ submatrixUnitSphere n k ↔ ‖x‖ = 1 ∧ ∀ i : Fin n, x i = 0 ∨ x i = 1 / √(k : ℝ) := by rfl

/-- For $1 \le k$, a $\{0, 1 / \sqrt{k}\}$-valued vector has unit $\ell_2$ norm iff its coordinates
sum to $\sqrt{k}$. -/
theorem submatrixUnitSphere_eq_sum {n k : ℕ} (hk : 1 ≤ k) :
    submatrixUnitSphere n k = {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin n, x i = 0 ∨ x i = 1 / √(k : ℝ)) ∧ ∑ i : Fin n, x i = √(k : ℝ)} := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  ext x; simp only [mem_submatrixUnitSphere_iff, Set.mem_ofPred_eq]
  have hsq_eq : ∀ (hcoord : ∀ i : Fin n, x i = 0 ∨ x i = 1 / √(k : ℝ)),
      ∑ i : Fin n, (x i) ^ 2 = (1 / √(k : ℝ)) * ∑ i : Fin n, x i := fun hcoord ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases hcoord i with hi | hi <;> simp [hi, sq]
  refine ⟨fun ⟨hnorm, hcoord⟩ ↦ ⟨hcoord, ?_⟩, fun ⟨hcoord, hsum⟩ ↦ ⟨?_, hcoord⟩⟩
  · have h1 : (1 / √(k : ℝ)) * ∑ i : Fin n, x i = 1 := by
      rw [← hsq_eq hcoord, ← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
    calc ∑ i : Fin n, x i = √(k : ℝ) * ((1 / √(k : ℝ)) * ∑ i : Fin n, x i) := by field_simp
      _ = √(k : ℝ) := by rw [h1, mul_one]
  · have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, hsq_eq hcoord, hsum, one_div_mul_cancel hsqrt_ne]
    nlinarith [norm_nonneg x]

/-- Indicator vector in $\mathbb{R}^n$ of $S \subseteq \mathrm{Fin}\,n$ scaled by $1 / \sqrt{k}$. -/
noncomputable def submatrixIndicatorVec {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i ∈ S then 1 / √(k : ℝ) else 0)
theorem submatrixIndicatorVec_def {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    submatrixIndicatorVec k S = WithLp.toLp 2 (fun i ↦ if i ∈ S then 1 / √(k : ℝ) else 0) := by rfl
@[simp, grind =]
theorem submatrixIndicatorVec_apply {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    submatrixIndicatorVec k S i = if i ∈ S then 1 / √(k : ℝ) else 0 := by rfl

private lemma sum_mul_submatrixIndicatorVec {n : ℕ} (k : ℕ) (f : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i : Fin n, f i * submatrixIndicatorVec k S i) = (1 / √(k : ℝ)) * ∑ i ∈ S, f i := by
  simp only [submatrixIndicatorVec_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- For $1 \le k$ and $|S| = k$, `submatrixIndicatorVec k S ∈ submatrixUnitSphere n k`. -/
theorem submatrixIndicatorVec_mem_submatrixUnitSphere {n k : ℕ} {S : Finset (Fin n)}
    (hk : 1 ≤ k) (hS : S.card = k) : submatrixIndicatorVec k S ∈ submatrixUnitSphere n k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  rw [submatrixUnitSphere_eq_sum hk, Set.mem_ofPred_eq]
  refine ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], ?_⟩
  simp only [submatrixIndicatorVec_apply, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, hS]
  field_simp; exact (Real.sq_sqrt hk_pos.le).symm

/-- For $1 \le k$, every $x \in \mathrm{submatrixUnitSphere}\,n\,k$ equals the normalized indicator
vector of its support $\{i \mid x_i \ne 0\}$. -/
theorem submatrixIndicatorVec_filter_ne_zero {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hk : 1 ≤ k) (hx : x ∈ submatrixUnitSphere n k) :
    submatrixIndicatorVec k (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = x := by
  have hk_ne : k ≠ 0 := by omega
  ext i; change submatrixIndicatorVec k (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) i = x i
  rw [submatrixIndicatorVec_apply]; rcases hx.2 i with hi | hi <;> simp [hi, hk_ne]

/-- For $1 \le k$, the support of any $x \in \mathrm{submatrixUnitSphere}\,n\,k$ has size $k$. -/
theorem card_filter_ne_zero_of_mem_submatrixUnitSphere {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hk : 1 ≤ k) (hx : x ∈ submatrixUnitSphere n k) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card = k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsum : ∑ i : Fin n, x i = √(k : ℝ) := by rw [submatrixUnitSphere_eq_sum hk] at hx; exact hx.2
  rw [← submatrixIndicatorVec_filter_ne_zero hk hx] at hsum
  simp only [submatrixIndicatorVec_apply, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hcast : ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ℝ) = (k : ℝ) := by
    have hmul := congr_arg (fun t : ℝ ↦ t * √(k : ℝ)) hsum
    field_simp at hmul; rwa [Real.sq_sqrt hk_pos.le] at hmul
  exact Nat.cast_inj.mp hcast

/-- For $1 \le k$, `submatrixIndicatorVec k S ∈ submatrixUnitSphere n k` iff $|S| = k$. -/
theorem submatrixIndicatorVec_mem_submatrixUnitSphere_iff {n k : ℕ} {S : Finset (Fin n)}
    (hk : 1 ≤ k) : submatrixIndicatorVec k S ∈ submatrixUnitSphere n k ↔ S.card = k := by
  refine ⟨fun hmem ↦ ?_, submatrixIndicatorVec_mem_submatrixUnitSphere hk⟩
  have hk_ne : k ≠ 0 := by omega
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ submatrixIndicatorVec k S i ≠ 0) = S := by
    ext i; rw [Finset.mem_filter, submatrixIndicatorVec_apply]
    by_cases hi : i ∈ S <;> simp [hi, hk_ne]
  exact hfilter ▸ card_filter_ne_zero_of_mem_submatrixUnitSphere hk hmem

/-- For $1 \le k$, `submatrixUnitSphere n k` is the image of `Finset.univ.powersetCard k` under
`submatrixIndicatorVec k`. -/
theorem submatrixUnitSphere_eq_image_powersetCard {n k : ℕ} (hk : 1 ≤ k) : submatrixUnitSphere n k =
    submatrixIndicatorVec k '' ↑((Finset.univ : Finset (Fin n)).powersetCard k) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun hx ↦ ⟨Finset.univ.filter fun i : Fin n ↦ x i ≠ 0,
    card_filter_ne_zero_of_mem_submatrixUnitSphere hk hx,
    submatrixIndicatorVec_filter_ne_zero hk hx⟩,
    by rintro ⟨S, hS, rfl⟩; exact submatrixIndicatorVec_mem_submatrixUnitSphere hk hS⟩

/-- `submatrixUnitSphere n k` is finite for all $n, k \in \mathbb{N}$. -/
theorem finite_submatrixUnitSphere (n k : ℕ) : (submatrixUnitSphere n k).Finite := by
  have hB : (Set.pi Set.univ fun _ : Fin n ↦ ({0, 1 / √(k : ℝ)} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ (Set.finite_singleton _).insert 0
  refine Set.Finite.of_finite_image (f := WithLp.ofLp) (hB.subset ?_)
    (WithLp.ofLp_injective 2).injOn
  rintro _ ⟨x, hx, rfl⟩ i -; exact hx.2 i

/-- For $1 \le k$ and $k \le n$, `submatrixUnitSphere n k` is nonempty. -/
theorem nonempty_submatrixUnitSphere {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (submatrixUnitSphere n k).Nonempty := by
  obtain ⟨S, hS⟩ := (Finset.powersetCard_nonempty.mpr (by simpa using hkn) :
    ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty)
  exact ⟨submatrixIndicatorVec k S,
    submatrixIndicatorVec_mem_submatrixUnitSphere hk (Finset.mem_powersetCard.mp hS).2⟩

private theorem submatrixUnitSphere_eq_empty {n k : ℕ} (h : k = 0 ∨ n < k) :
    submatrixUnitSphere n k = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  rcases h with rfl | hnk
  · have hx0 : x = 0 := by ext i; rcases hx.2 i with hi | hi <;> simp [hi]
    have hnorm := hx.1; simp [hx0] at hnorm
  · have hcard := card_filter_ne_zero_of_mem_submatrixUnitSphere (by omega) hx
    have hle : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ n := by
      simpa using (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card_le_univ
    omega

/-- Euclidean inner product $\langle y, A x \rangle_{\mathbb{R}}$ equals $y \cdot (A x)$. -/
theorem inner_toEuclideanLin_eq_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Double-sum expansion $\langle y, A x \rangle_{\mathbb{R}} = \sum_i \sum_j y_i A_{i j} x_j$. -/
theorem inner_toEuclideanLin_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
  rw [inner_toEuclideanLin_eq_dotProduct, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem inner_toEuclideanLin_submatrixIndicatorVec {m n : ℕ} (k₁ k₂ : ℕ)
    (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    ⟪submatrixIndicatorVec k₁ I₁, A.toEuclideanLin (submatrixIndicatorVec k₂ I₂)⟫_ℝ =
      (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * ∑ i ∈ I₁, ∑ j ∈ I₂, A i j := by
  rw [inner_toEuclideanLin_eq_sum, Real.sqrt_mul (Nat.cast_nonneg k₁)]
  have hrow : ∀ i : Fin m,
      (∑ j : Fin n, submatrixIndicatorVec k₁ I₁ i * A i j * submatrixIndicatorVec k₂ I₂ j) =
        ((1 / √(k₂ : ℝ)) * ∑ j ∈ I₂, A i j) * submatrixIndicatorVec k₁ I₁ i := fun i ↦ by
    rw [sum_mul_submatrixIndicatorVec k₂ (fun j ↦ submatrixIndicatorVec k₁ I₁ i * A i j) I₂,
      ← Finset.mul_sum]; ring
  simp_rw [hrow]
  rw [sum_mul_submatrixIndicatorVec, ← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]

/-- Predicate that $(x, y) \in \mathcal{S}_x \times \mathcal{S}_y$ maximizes
$\langle y, A x \rangle_{\mathbb{R}}$ on the indicator spheres. -/
def IsMaxAvgSubmatrixVecPair {m n : ℕ} (k₁ k₂ : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ submatrixUnitSphere n k₂ ∧ y ∈ submatrixUnitSphere m k₁ ∧
    ∀ x' ∈ submatrixUnitSphere n k₂, ∀ y' ∈ submatrixUnitSphere m k₁,
      ⟪y', A.toEuclideanLin x'⟫_ℝ ≤ ⟪y, A.toEuclideanLin x⟫_ℝ
@[simp, grind =]
theorem isMaxAvgSubmatrixVecPair_iff {m n k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsMaxAvgSubmatrixVecPair k₁ k₂ A x y ↔ x ∈ submatrixUnitSphere n k₂ ∧
      y ∈ submatrixUnitSphere m k₁ ∧ ∀ x' ∈ submatrixUnitSphere n k₂,
        ∀ y' ∈ submatrixUnitSphere m k₁,
          ⟪y', A.toEuclideanLin x'⟫_ℝ ≤ ⟪y, A.toEuclideanLin x⟫_ℝ := by rfl

/-- Equivalence between `IsMaxAvgSubmatrixVecPair` on indicator vectors and
`IsMaxAvgSubmatrixPair` when $1 \le k_1, k_2$. -/
theorem isMaxAvgSubmatrixVecPair_submatrixIndicatorVec_iff {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (A : Matrix (Fin m) (Fin n) ℝ)
    (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)) :
    IsMaxAvgSubmatrixVecPair k₁ k₂ A (submatrixIndicatorVec k₂ I₂) (submatrixIndicatorVec k₁ I₁) ↔
      IsMaxAvgSubmatrixPair k₁ k₂ A I₁ I₂ := by
  have hk_pos : (0 : ℝ) < 1 / √((k₁ : ℝ) * (k₂ : ℝ)) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)))
  rw [isMaxAvgSubmatrixVecPair_iff, isMaxAvgSubmatrixPair_iff,
    submatrixIndicatorVec_mem_submatrixUnitSphere_iff hk₂,
    submatrixIndicatorVec_mem_submatrixUnitSphere_iff hk₁]
  refine ⟨fun ⟨hI₂, hI₁, hmax⟩ ↦ ⟨hI₁, hI₂, fun J₁ J₂ hJ₁ hJ₂ ↦ ?_⟩,
    fun ⟨hI₁, hI₂, hmax⟩ ↦ ⟨hI₂, hI₁, fun x' hx' y' hy' ↦ ?_⟩⟩
  · have hle := hmax (submatrixIndicatorVec k₂ J₂)
      (submatrixIndicatorVec_mem_submatrixUnitSphere hk₂ hJ₂) (submatrixIndicatorVec k₁ J₁)
      (submatrixIndicatorVec_mem_submatrixUnitSphere hk₁ hJ₁)
    rw [inner_toEuclideanLin_submatrixIndicatorVec,
      inner_toEuclideanLin_submatrixIndicatorVec] at hle
    exact le_of_mul_le_mul_left hle hk_pos
  · rw [← submatrixIndicatorVec_filter_ne_zero hk₂ hx',
      ← submatrixIndicatorVec_filter_ne_zero hk₁ hy',
      inner_toEuclideanLin_submatrixIndicatorVec, inner_toEuclideanLin_submatrixIndicatorVec]
    exact mul_le_mul_of_nonneg_left
      (hmax _ _ (card_filter_ne_zero_of_mem_submatrixUnitSphere hk₁ hy')
        (card_filter_ne_zero_of_mem_submatrixUnitSphere hk₂ hx')) hk_pos.le

/-- Characterization of `IsMaxAvgSubmatrixVecPair` via `IsMaxAvgSubmatrixPair` ($1 \le k_1,
k_2$). -/
theorem isMaxAvgSubmatrixVecPair_iff_exists_isMaxAvgSubmatrixPair {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsMaxAvgSubmatrixVecPair k₁ k₂ A x y ↔
      ∃ (I₁ : Finset (Fin m)) (I₂ : Finset (Fin n)), IsMaxAvgSubmatrixPair k₁ k₂ A I₁ I₂ ∧
        x = submatrixIndicatorVec k₂ I₂ ∧ y = submatrixIndicatorVec k₁ I₁ :=
  ⟨fun h ↦ ⟨Finset.univ.filter fun i ↦ y i ≠ 0, Finset.univ.filter fun j ↦ x j ≠ 0, by
    rwa [← isMaxAvgSubmatrixVecPair_submatrixIndicatorVec_iff hk₁ hk₂,
      submatrixIndicatorVec_filter_ne_zero hk₂ h.1, submatrixIndicatorVec_filter_ne_zero hk₁ h.2.1],
    (submatrixIndicatorVec_filter_ne_zero hk₂ h.1).symm,
    (submatrixIndicatorVec_filter_ne_zero hk₁ h.2.1).symm⟩,
    by rintro ⟨I₁, I₂, hp, rfl, rfl⟩
       exact (isMaxAvgSubmatrixVecPair_submatrixIndicatorVec_iff hk₁ hk₂ A I₁ I₂).mpr hp⟩

/-- Existence of an optimal indicator-sphere pair when $1 \le k_1 \le m$ and $1 \le k_2 \le n$. -/
theorem exists_isMaxAvgSubmatrixVecPair {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x y, IsMaxAvgSubmatrixVecPair k₁ k₂ A x y :=
  let ⟨I₁, I₂, hp⟩ := exists_isMaxAvgSubmatrixPair hk₁m hk₂n A
  ⟨submatrixIndicatorVec k₂ I₂, submatrixIndicatorVec k₁ I₁,
    (isMaxAvgSubmatrixVecPair_submatrixIndicatorVec_iff hk₁ hk₂ A I₁ I₂).mpr hp⟩

/-- Any optimal indicator-sphere pair $(x, y)$ ($1 \le k_1, k_2$) achieves `maxAvgSubmatrix k₁ k₂ A`
upon scaling by $(k_1 k_2)^{-1/2}$. -/
theorem IsMaxAvgSubmatrixVecPair.inner_eq {m n k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (h : IsMaxAvgSubmatrixVecPair k₁ k₂ A x y) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * ⟪y, A.toEuclideanLin x⟫_ℝ = maxAvgSubmatrix k₁ k₂ A := by
  obtain ⟨I₁, I₂, hp, rfl, rfl⟩ :=
    (isMaxAvgSubmatrixVecPair_iff_exists_isMaxAvgSubmatrixPair hk₁ hk₂ A x y).mp h
  rw [inner_toEuclideanLin_submatrixIndicatorVec, ← mul_assoc,
    one_div_sqrt_mul_self (mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)),
    ← hp.submatrixAvg_eq hk₁ hk₂, submatrixAvg_def, hp.1, hp.2.1]

/-- Random-primal representation: for $1 \le k_1 \le m$ and $1 \le k_2 \le n$,
`maxAvgSubmatrix k₁ k₂ A` equals $(k_1 k_2)^{-1/2} \sup_{x, y} \langle y, A x \rangle_{\mathbb{R}}$.
-/
theorem maxAvgSubmatrix_eq_sSup_submatrixUnitSphere {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    maxAvgSubmatrix k₁ k₂ A = (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ⟪p.2, A.toEuclideanLin p.1⟫_ℝ) ''
        (submatrixUnitSphere n k₂ ×ˢ submatrixUnitSphere m k₁)) := by
  obtain ⟨x, y, hxy⟩ := exists_isMaxAvgSubmatrixVecPair hk₁ hk₁m hk₂ hk₂n A
  rw [csSup_image_eq_of_mem_max
    ((finite_submatrixUnitSphere n k₂).prod (finite_submatrixUnitSphere m k₁))
    (x₀ := (x, y)) ⟨hxy.1, hxy.2.1⟩ (fun p hp ↦ hxy.2.2 p.1 hp.1 p.2 hp.2), hxy.inner_eq hk₁ hk₂]

/-! ### 3. Exact Discrete-Lagrangian Duality -/

/-- Maximum of $y \mapsto \sum_{i = 0}^{m - 1} h_i y_i$ over `submatrixUnitSphere m k`. -/
noncomputable def submatrixMaxLinear {m : ℕ} (k : ℕ) (h : Fin m → ℝ) : ℝ :=
  sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, h i * y i) '' submatrixUnitSphere m k)
theorem submatrixMaxLinear_def {m : ℕ} (k : ℕ) (h : Fin m → ℝ) : submatrixMaxLinear k h =
    sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, h i * y i) ''
      submatrixUnitSphere m k) := by rfl

/-- Combinatorial representation of `submatrixMaxLinear k h` as $k^{-1/2}$ times the maximum sum of
$k$ coordinates of $h$ when $1 \le k \le m$. -/
theorem submatrixMaxLinear_eq_sup'_powersetCard {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (h : Fin m → ℝ) : submatrixMaxLinear k h = (1 / √(k : ℝ)) *
      ((Finset.univ : Finset (Fin m)).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hkm)) (fun S ↦ ∑ i ∈ S, h i) := by
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hkm)
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ (fun T ↦ ∑ i ∈ T, h i) hne
  rw [submatrixMaxLinear_def, le_antisymm (Finset.sup'_le _ _ hmax)
      (Finset.le_sup' (fun T : Finset (Fin m) ↦ ∑ i ∈ T, h i) hS), ← sum_mul_submatrixIndicatorVec]
  refine csSup_image_eq_of_mem_max (finite_submatrixUnitSphere m k)
    (submatrixIndicatorVec_mem_submatrixUnitSphere hk (Finset.mem_powersetCard.mp hS).2)
    fun y hy ↦ ?_
  rw [submatrixUnitSphere_eq_image_powersetCard hk] at hy; rcases hy with ⟨T, hT, rfl⟩
  rw [sum_mul_submatrixIndicatorVec, sum_mul_submatrixIndicatorVec]
  exact mul_le_mul_of_nonneg_left (hmax T hT) (by positivity)

private theorem linear_neg_le_lagrangian {m k : ℕ} (hk : 1 ≤ k) (h : Fin m → ℝ)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ submatrixUnitSphere m k) (ν : ℝ) :
    ∑ i : Fin m, (-h i) * y i ≤
      -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ) := by
  have hy_sum : ∑ i, y i = √(k : ℝ) := by rw [submatrixUnitSphere_eq_sum hk] at hy; exact hy.2
  have hpt : ∀ i : Fin m, -(h i + ν) * y i ≤ -(1 / √(k : ℝ)) * min (h i + ν) 0 := fun i ↦ by
    rcases hy.2 i with hi | hi
    · rw [hi, mul_zero, neg_mul, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_right _ _)
    · rw [hi]; linarith [mul_le_mul_of_nonneg_left (min_le_left (h i + ν) 0)
        (by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ))]
  have hsum_le : ∑ i : Fin m, -(h i + ν) * y i ≤ -(1 / √(k : ℝ)) * ∑ i : Fin m, min (h i + ν) 0 :=
    (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (Finset.mul_sum _ _ _).symm
  have hdecomp : (∑ i : Fin m, -(h i + ν) * y i) + ν * √(k : ℝ) = ∑ i : Fin m, (-h i) * y i := by
    rw [← hy_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Weak Lagrangian duality for `submatrixMaxLinear k (-h)` ($1 \le k \le m$). -/
theorem submatrixMaxLinear_neg_le {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) (ν : ℝ) :
    submatrixMaxLinear k (-h) ≤ -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ) :=
  csSup_le ((nonempty_submatrixUnitSphere hk hkm).image _)
    (by rintro _ ⟨y, hy, rfl⟩; exact linear_neg_le_lagrangian hk h hy ν)

/-- Lower boundedness of the discrete Lagrangian objective on $\mathbb{R}$ when $1 \le k \le m$. -/
theorem bddBelow_range_submatrixLagrangian {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) :
    BddBelow (Set.range fun ν : ℝ ↦
      -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ)) :=
  ⟨submatrixMaxLinear k (-h), by rintro _ ⟨ν, rfl⟩; exact submatrixMaxLinear_neg_le hk hkm h ν⟩

/-- Attainment of the Lagrangian objective at $\nu^* = -h_{\sigma(k - 1)}$ (`Tuple.sort`). -/
theorem submatrixLagrangian_neg_sort_eq {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) :
    let ν := -h (Tuple.sort h ⟨k - 1, by omega⟩);
    -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ) =
      submatrixMaxLinear k (-h) := by
  intro ν; refine le_antisymm ?_ (submatrixMaxLinear_neg_le hk hkm h ν)
  let σ := Tuple.sort h; let j₀ : Fin m := ⟨k - 1, by omega⟩
  have hj₀_val : j₀.val + 1 = k := by simp [j₀]; omega
  have hmono : ∀ ⦃i j : Fin m⦄, i ≤ j → h (σ i) ≤ h (σ j) := Tuple.monotone_sort h
  let S : Finset (Fin m) := (Finset.Iic j₀).map σ.toEmbedding
  have hS_card : S.card = k := by rw [Finset.card_map, Fin.card_Iic, hj₀_val]
  have hsum_min : ∑ i : Fin m, min (h i + ν) 0 = (∑ i ∈ S, h i) - (k : ℝ) * h (σ j₀) := by
    rw [← Equiv.sum_comp σ]
    have hite : ∀ j : Fin m, min (h (σ j) + ν) 0 = if j ≤ j₀ then h (σ j) - h (σ j₀) else 0 :=
      fun j ↦ by
        change min (h (σ j) + -h (σ j₀)) 0 = if j ≤ j₀ then h (σ j) - h (σ j₀) else 0
        by_cases hj : j ≤ j₀
        · simp only [hj, ↓reduceIte]; exact min_eq_left (by linarith [hmono hj])
        · simp only [hj, ↓reduceIte]; exact min_eq_right (by linarith [hmono (le_of_not_ge hj)])
    simp_rw [hite]
    rw [← Finset.sum_filter,
      show (Finset.univ.filter fun j : Fin m ↦ j ≤ j₀) = Finset.Iic j₀ by ext; simp,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fin.card_Iic,
      show ((j₀.val + 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast hj₀_val, Finset.sum_map]
    rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hlhs : -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ) =
      ∑ i : Fin m, (-h i) * submatrixIndicatorVec k S i := by
    rw [hsum_min, sum_mul_submatrixIndicatorVec (f := fun i ↦ -h i), Finset.sum_neg_distrib]
    change -(1 / √(k : ℝ)) * ((∑ i ∈ S, h i) - (k : ℝ) * h (σ j₀)) + (-h (σ j₀)) * √(k : ℝ) =
      (1 / √(k : ℝ)) * -∑ i ∈ S, h i
    field_simp; rw [Real.sq_sqrt hk_pos.le]; ring
  rw [hlhs]
  exact le_csSup ((finite_submatrixUnitSphere m k).image _).bddAbove
    ⟨submatrixIndicatorVec k S, submatrixIndicatorVec_mem_submatrixUnitSphere hk hS_card, rfl⟩

/-- Optimal scalar multiplier attaining `submatrixMaxLinear k (-h)` when $1 \le k \le m$. -/
theorem exists_eq_submatrixMaxLinear_neg {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) :
    ∃ ν : ℝ, -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ) =
      submatrixMaxLinear k (-h) :=
  ⟨-h (Tuple.sort h ⟨k - 1, by omega⟩), submatrixLagrangian_neg_sort_eq hk hkm h⟩

/-- Exact discrete-Lagrangian duality for `submatrixMaxLinear k (-h)` when $1 \le k \le m$. -/
theorem submatrixMaxLinear_neg_eq_sInf {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) :
    submatrixMaxLinear k (-h) = sInf (Set.range fun ν : ℝ ↦
      -(1 / √(k : ℝ)) * (∑ i : Fin m, min (h i + ν) 0) + ν * √(k : ℝ)) := by
  refine le_antisymm (le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨ν, rfl⟩; exact submatrixMaxLinear_neg_le hk hkm h ν)) ?_
  obtain ⟨ν, hν⟩ := exists_eq_submatrixMaxLinear_neg hk hkm h
  exact hν ▸ csInf_le (bddBelow_range_submatrixLagrangian hk hkm h) ⟨ν, rfl⟩

/-- Lagrangian bound on `submatrixMaxLinear k h` via $\min(-h_i + \nu, 0)$ ($1 \le k \le m$). -/
theorem submatrixMaxLinear_le_neg_min {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ)
    (ν : ℝ) : submatrixMaxLinear k h ≤
      -(1 / √(k : ℝ)) * (∑ i : Fin m, min (-h i + ν) 0) + ν * √(k : ℝ) := by
  simpa using submatrixMaxLinear_neg_le hk hkm (-h) ν

/-- Exact discrete-Lagrangian formula for `submatrixMaxLinear k h` via $\min(-h_i + \nu, 0)$
($1 \le k \le m$). -/
theorem submatrixMaxLinear_eq_sInf_neg_min {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) :
    submatrixMaxLinear k h = sInf (Set.range fun ν : ℝ ↦
      -(1 / √(k : ℝ)) * (∑ i : Fin m, min (-h i + ν) 0) + ν * √(k : ℝ)) := by
  simpa using submatrixMaxLinear_neg_eq_sInf hk hkm (-h)

private lemma posPart_lagrangian_eq_neg_min {m : ℕ} (k : ℕ) (h : Fin m → ℝ) (ν : ℝ) :
    (1 / √(k : ℝ)) * (∑ i : Fin m, max (h i - ν) 0) + ν * √(k : ℝ) =
      -(1 / √(k : ℝ)) * (∑ i : Fin m, min (-h i + ν) 0) + ν * √(k : ℝ) := by
  have hsum : ∑ i : Fin m, max (h i - ν) 0 = -∑ i : Fin m, min (-h i + ν) 0 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (h i) ν with hle | hge
    · rw [max_eq_right (by linarith), min_eq_right (by linarith), neg_zero]
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  rw [hsum]; ring

/-- Lagrangian bound on `submatrixMaxLinear k h` via $\max(h_i - \nu, 0)$ ($1 \le k \le m$). -/
theorem submatrixMaxLinear_le_posPart {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ)
    (ν : ℝ) : submatrixMaxLinear k h ≤
      (1 / √(k : ℝ)) * (∑ i : Fin m, max (h i - ν) 0) + ν * √(k : ℝ) := by
  rw [posPart_lagrangian_eq_neg_min]; exact submatrixMaxLinear_le_neg_min hk hkm h ν

/-- Exact discrete-Lagrangian formula for `submatrixMaxLinear k h` via $\max(h_i - \nu, 0)$
($1 \le k \le m$). -/
theorem submatrixMaxLinear_eq_sInf_posPart {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h : Fin m → ℝ) :
    submatrixMaxLinear k h = sInf (Set.range fun ν : ℝ ↦
      (1 / √(k : ℝ)) * (∑ i : Fin m, max (h i - ν) 0) + ν * √(k : ℝ)) := by
  rw [submatrixMaxLinear_eq_sInf_neg_min hk hkm h]
  exact congr_arg sInf (congr_arg Set.range (funext fun ν ↦
    (posPart_lagrangian_eq_neg_min k h ν).symm))

/-! ### 4. Plain Random Dual and Lifted Random Dual -/

/-- Plain random dual functional $L(h, g) = (k_1 k_2)^{-1/2} \sup_{x \in \mathcal{S}_x, y \in
\mathcal{S}_y} (h^\top y + g^\top x)$ for $h \in \mathbb{R}^m$ and $g \in \mathbb{R}^n$. -/
noncomputable def plainRandomDual {m n : ℕ} (k₁ k₂ : ℕ) (h : Fin m → ℝ) (g : Fin n → ℝ) : ℝ :=
  (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
    sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (∑ i : Fin m, h i * p.2 i) + (∑ j : Fin n, g j * p.1 j)) ''
      (submatrixUnitSphere n k₂ ×ˢ submatrixUnitSphere m k₁))
theorem plainRandomDual_def {m n : ℕ} (k₁ k₂ : ℕ) (h : Fin m → ℝ) (g : Fin n → ℝ) :
    plainRandomDual k₁ k₂ h g = (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (∑ i : Fin m, h i * p.2 i) + (∑ j : Fin n, g j * p.1 j)) ''
        (submatrixUnitSphere n k₂ ×ˢ submatrixUnitSphere m k₁)) := by rfl

/-- Decoupling of `plainRandomDual` into the sum of row and column `submatrixMaxLinear` functionals
when $1 \le k_1 \le m$ and $1 \le k_2 \le n$. -/
theorem plainRandomDual_eq_add {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    (h : Fin m → ℝ) (g : Fin n → ℝ) : plainRandomDual k₁ k₂ h g =
      (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * (submatrixMaxLinear k₁ h + submatrixMaxLinear k₂ g) := by
  rw [plainRandomDual_def]; congr 1
  obtain ⟨y₀, hy₀, hvy⟩ := (submatrixUnitSphere m k₁).exists_max_image
    (fun y ↦ ∑ i : Fin m, h i * y i) (finite_submatrixUnitSphere m k₁)
    (nonempty_submatrixUnitSphere hk₁ hk₁m)
  obtain ⟨x₀, hx₀, hvx⟩ := (submatrixUnitSphere n k₂).exists_max_image
    (fun x ↦ ∑ j : Fin n, g j * x j) (finite_submatrixUnitSphere n k₂)
    (nonempty_submatrixUnitSphere hk₂ hk₂n)
  rw [submatrixMaxLinear_def, csSup_image_eq_of_mem_max (finite_submatrixUnitSphere m k₁) hy₀ hvy,
    submatrixMaxLinear_def, csSup_image_eq_of_mem_max (finite_submatrixUnitSphere n k₂) hx₀ hvx]
  exact csSup_image_eq_of_mem_max
    ((finite_submatrixUnitSphere n k₂).prod (finite_submatrixUnitSphere m k₁))
    (x₀ := (x₀, y₀)) ⟨hx₀, hy₀⟩ fun p hp ↦ add_le_add (hvy p.2 hp.2) (hvx p.1 hp.1)

private lemma mul_submatrixMaxLinear_neg_eq_sInf {d k₁' k₂' : ℕ}
    (hd₁ : 1 ≤ k₁') (hd₁m : k₁' ≤ d) (hd₂ : 1 ≤ k₂') (v : Fin d → ℝ) :
    (1 / √((k₁' : ℝ) * (k₂' : ℝ))) * submatrixMaxLinear k₁' (-v) =
      (1 / ((k₁' : ℝ) * √(k₂' : ℝ))) *
        sInf (Set.range fun ν : ℝ ↦ -(∑ i : Fin d, min (v i + ν) 0) + ν * (k₁' : ℝ)) := by
  have hk₁_pos : (0 : ℝ) < k₁' := Nat.cast_pos.mpr hd₁
  have hk₂_pos : (0 : ℝ) < k₂' := Nat.cast_pos.mpr hd₂
  have hsqrt₁_ne : √(k₁' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk₁_pos).ne'
  have hsqrt₂_ne : √(k₂' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk₂_pos).ne'
  have hscale : ∀ ν : ℝ, -(1 / √(k₁' : ℝ)) * (∑ i : Fin d, min (v i + ν) 0) + ν * √(k₁' : ℝ) =
      (1 / √(k₁' : ℝ)) * (-(∑ i : Fin d, min (v i + ν) 0) + ν * (k₁' : ℝ)) := fun ν ↦ by
    field_simp; rw [Real.sq_sqrt hk₁_pos.le]; ring
  obtain ⟨ν₀, hν₀⟩ := exists_eq_submatrixMaxLinear_neg hd₁ hd₁m v
  have hmin_le : ∀ ν : ℝ, -(∑ i : Fin d, min (v i + ν₀) 0) + ν₀ * (k₁' : ℝ) ≤
      -(∑ i : Fin d, min (v i + ν) 0) + ν * (k₁' : ℝ) := fun ν ↦ by
    have hle := submatrixMaxLinear_neg_le hd₁ hd₁m v ν
    rw [← hν₀, hscale ν₀, hscale ν] at hle
    exact le_of_mul_le_mul_left hle (one_div_pos.mpr (Real.sqrt_pos.mpr hk₁_pos))
  have hsInf : sInf (Set.range fun ν : ℝ ↦ -(∑ i : Fin d, min (v i + ν) 0) + ν * (k₁' : ℝ)) =
      -(∑ i : Fin d, min (v i + ν₀) 0) + ν₀ * (k₁' : ℝ) :=
    le_antisymm (csInf_le ⟨_, by rintro _ ⟨ν, rfl⟩; exact hmin_le ν⟩ ⟨ν₀, rfl⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨ν, rfl⟩; exact hmin_le ν))
  rw [← hν₀, hscale ν₀, hsInf, ← mul_assoc]; congr 1
  rw [Real.sqrt_mul hk₁_pos.le]; field_simp; rw [Real.sq_sqrt hk₁_pos.le]

/-- Exact separable scalar-infimum formula for `plainRandomDual k₁ k₂ (-h) (-g)` when
$1 \le k_1 \le m$ and $1 \le k_2 \le n$. -/
theorem plainRandomDual_neg_eq_sInf_add {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    (h : Fin m → ℝ) (g : Fin n → ℝ) : plainRandomDual k₁ k₂ (-h) (-g) =
      (1 / ((k₁ : ℝ) * √(k₂ : ℝ))) *
        sInf (Set.range fun ν₁ : ℝ ↦ -(∑ i : Fin m, min (h i + ν₁) 0) + ν₁ * (k₁ : ℝ)) +
      (1 / ((k₂ : ℝ) * √(k₁ : ℝ))) *
        sInf (Set.range fun ν₂ : ℝ ↦ -(∑ j : Fin n, min (g j + ν₂) 0) + ν₂ * (k₂ : ℝ)) := by
  rw [plainRandomDual_eq_add hk₁ hk₁m hk₂ hk₂n, mul_add,
    mul_submatrixMaxLinear_neg_eq_sInf hk₁ hk₁m hk₂ h,
    show √((k₁ : ℝ) * (k₂ : ℝ)) = √((k₂ : ℝ) * (k₁ : ℝ)) by rw [mul_comm],
    mul_submatrixMaxLinear_neg_eq_sInf hk₂ hk₂n hk₁ g]

/-- Lifted random dual objective in $c_3 > 0$ before the outer $(k_1 k_2)^{-1/2}$ normalization:
$-c_3 / 2 + c_3^{-1} \log \mathbb{E}[e^{c_3 \max_y h^\top y}]
+ c_3^{-1} \log \mathbb{E}[e^{c_3 \max_x g^\top x}]$ under standard Gaussian product measures. -/
noncomputable def liftedRandomDualObj (m n k₁ k₂ : ℕ) (c₃ : ℝ) : ℝ :=
  -(c₃ / 2) +
    (1 / c₃) * Real.log (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
    (1 / c₃) * Real.log (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
theorem liftedRandomDualObj_def (m n k₁ k₂ : ℕ) (c₃ : ℝ) :
    liftedRandomDualObj m n k₁ k₂ c₃ = -(c₃ / 2) +
      (1 / c₃) * Real.log (∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k₁ h)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
      (1 / c₃) * Real.log (∫ g : Fin n → ℝ, Real.exp (c₃ * submatrixMaxLinear k₂ g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by rfl

/-- Lifted random dual value $L^{(2)} = (k_1 k_2)^{-1/2} \inf_{c_3 > 0}
\mathrm{liftedRandomDualObj}\,m\,n\,k_1\,k_2\,c_3$. -/
noncomputable def liftedRandomDual (m n k₁ k₂ : ℕ) : ℝ :=
  (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * sInf (liftedRandomDualObj m n k₁ k₂ '' Set.Ioi (0 : ℝ))
theorem liftedRandomDual_def (m n k₁ k₂ : ℕ) : liftedRandomDual m n k₁ k₂ =
    (1 / √((k₁ : ℝ) * (k₂ : ℝ))) * sInf (liftedRandomDualObj m n k₁ k₂ '' Set.Ioi (0 : ℝ)) := by rfl

/-- Continuity of `submatrixMaxLinear k` on $\mathbb{R}^m$ for all $m, k \in \mathbb{N}$. -/
@[fun_prop]
theorem continuous_submatrixMaxLinear (m k : ℕ) :
    Continuous (submatrixMaxLinear k : (Fin m → ℝ) → ℝ) := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · rw [show (submatrixMaxLinear k : (Fin m → ℝ) → ℝ) = fun h ↦
        (1 / √(k : ℝ)) * ((Finset.univ : Finset (Fin m)).powersetCard k).sup'
          (Finset.powersetCard_nonempty.mpr (by simpa using hk.2)) (fun S ↦ ∑ i ∈ S, h i) from
      funext fun h ↦ submatrixMaxLinear_eq_sup'_powersetCard hk.1 hk.2 h]
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun _ ↦
      ContinuousAt.finset_sup'_apply _ fun _ _ ↦
        (continuous_finsetSum _ fun i _ ↦ continuous_apply i).continuousAt)
  · have hempty : submatrixUnitSphere m k = ∅ := submatrixUnitSphere_eq_empty (by omega)
    rw [show (submatrixMaxLinear k : (Fin m → ℝ) → ℝ) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [submatrixMaxLinear_def, hempty]]
    exact continuous_const

/-- Linear $\ell_1$ growth bound $|\mathrm{submatrixMaxLinear}\,k\,h| \le k^{-1/2} \sum_i |h_i|$. -/
theorem abs_submatrixMaxLinear_le {m : ℕ} (k : ℕ) (h : Fin m → ℝ) :
    |submatrixMaxLinear k h| ≤ (1 / √(k : ℝ)) * ∑ i : Fin m, |h i| := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · rw [submatrixMaxLinear_eq_sup'_powersetCard hk.1 hk.2 h, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ))]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
    · obtain ⟨S, hS⟩ := (Finset.powersetCard_nonempty.mpr (by simpa using hk.2) :
        ((Finset.univ : Finset (Fin m)).powersetCard k).Nonempty)
      refine le_trans ?_ (Finset.le_sup' (fun T : Finset (Fin m) ↦ ∑ i ∈ T, h i) hS)
      have hle : ∑ i ∈ S, |h i| ≤ ∑ i : Fin m, |h i| :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (h i)
      have hneg : -(∑ i ∈ S, |h i|) ≤ ∑ i ∈ S, h i := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ ↦ neg_abs_le (h i)
      linarith
    · exact Finset.sup'_le _ _ fun S _ ↦ (Finset.sum_le_sum fun i _ ↦ le_abs_self (h i)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (h i))
  · rw [show submatrixMaxLinear k h = 0 by
      simp [submatrixMaxLinear_def, submatrixUnitSphere_eq_empty (n := m) (k := k) (by omega)],
      abs_zero]; positivity

/-- For every $c_3 \in \mathbb{R}$, $h \mapsto \exp(c_3 \cdot \mathrm{submatrixMaxLinear}\,k\,h)$
is integrable under the $m$-dimensional standard Gaussian product measure. -/
theorem integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal {m : ℕ} (k : ℕ) (c₃ : ℝ) :
    Integrable (fun h : Fin m → ℝ ↦ Real.exp (c₃ * submatrixMaxLinear k h))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let C : ℝ := |c₃| * (1 / √(k : ℝ))
  have h1d : Integrable (fun x : ℝ ↦ Real.exp (C * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun x : ℝ ↦ x) (t := C)
      (integrable_exp_mul_gaussianReal C) (integrable_exp_mul_gaussianReal (-C))
  refine (Integrable.fintype_prod fun _ : Fin m ↦ h1d).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_submatrixMaxLinear m k))).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, show C * ∑ i : Fin m, |h i| = |c₃| * ((1 / √(k : ℝ)) * ∑ i : Fin m, |h i|) by ring]
  exact mul_le_mul_of_nonneg_left (abs_submatrixMaxLinear_le k h) (abs_nonneg c₃)

/-- Positivity of $\int \exp(c_3 \cdot \mathrm{submatrixMaxLinear}\,k\,h)\,d\gamma^m(h) > 0$. -/
theorem integral_exp_mul_submatrixMaxLinear_pi_gaussianReal_pos {m : ℕ} (k : ℕ) (c₃ : ℝ) :
    0 < ∫ h : Fin m → ℝ, Real.exp (c₃ * submatrixMaxLinear k h)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k c₃),
    show Function.support (fun h : Fin m → ℝ ↦ Real.exp (c₃ * submatrixMaxLinear k h)) = Set.univ
      by ext; simp [(Real.exp_pos _).ne']]
  simp
end Papers.arxiv_2609_18312
