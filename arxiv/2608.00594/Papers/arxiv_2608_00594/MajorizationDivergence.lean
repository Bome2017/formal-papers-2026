module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "An Information
   Theoretic Treatment of Yager's Probability Distribution Negation", arXiv:2608.00594 (v1),
   https://arxiv.org/abs/2608.00594, DOI: https://doi.org/10.1007/s00500-026-11413-9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DoublyStochasticMajorization
public import Mathlib.Algebra.Order.Monovary
public import Papers.arxiv_2608_00594.Entropies

import Mathlib.Order.Prod.Lex.Basic

/-!
# Doubly Stochastic Majorization, Ergodicity Bounds, and the Ho–Verdú Divergence Inequality

Formalization of the second half of Section 2 (`\label{sec:pre}`, lines 371–415: doubly stochastic
matrices, and `\label{prop:divergence}`)
of Roberto Bruno and Ugo Vaccaro, *"An Information Theoretic Treatment of Yager's Probability
Distribution Negation"* (`arXiv:2608.00594v1`).

All doubly stochastic majorization equivalences and Dobrushin ergodicity-coefficient convex bounds
are stated directly on `doublyStochastic ℝ (Fin n)` and `Matrix.ergodicityCoeff` from
`PaperLib.Analysis.Convex.DoublyStochasticMajorization`. For the Ho–Verdú majorization–entropy
bound, we formalize both `Fin 2` and `Fin 3` counterexamples refuting
the unguarded statement and prove the sharp repaired inequality under `SimilarlyOrdered`.

## Main declarations

- Doubly stochastic matrices & Birkhoff–Hardy–Littlewood–Pólya:
  `mem_doublyStochastic_fin_iff`, `majorizedBy_iff_exists_doublyStochastic_vecMul`,
  `majorizedBy_iff_exists_doublyStochastic_mulVec`.
- Dobrushin ergodicity coefficient & Marshall–Olkin convex bound:
  `ergodicityCoeff_eq_one_sub_half_sup_doublyStochastic`,
  `sum_convexOn_vecMul_le_ergodicityCoeff`, `sum_convexOn_Icc_vecMul_le_ergodicityCoeff`,
  `sum_convexOn_mulVec_le_ergodicityCoeff`.
- Kullback–Leibler divergence & repaired Ho–Verdú inequality: `klDivBase2`, `klDivBase2_def`,
  `klDivBase2_eq_discreteKLDiv_div`,
  `SimilarlyOrdered`, `similarlyOrdered_iff`, `similarlyOrdered_iff_monovary`,
  `similarlyOrdered_iff_exists_perm_antitone`, `prop3_counterexample_fin2`,
  `prop3_counterexample_fin3`, `shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered`.

## Source correspondence

In `arXiv.tex` (`\label{sec:pre}`, lines 371–415):
- Doubly stochastic matrix definition (lines 371–382, Eqs. (7)–(9)):
  `mem_doublyStochastic_fin_iff` on `doublyStochastic ℝ (Fin n)`.
- `\label{prop:equivalence_maj}` (lines 385–387):
  `majorizedBy_iff_exists_doublyStochastic_vecMul`,
  `majorizedBy_iff_exists_doublyStochastic_mulVec`.
- `\label{Proposition.1}` (lines 389–402): `Matrix.ergodicityCoeff`,
  `ergodicityCoeff_eq_one_sub_half_sup_doublyStochastic`,
  `sum_convexOn_vecMul_le_ergodicityCoeff`, `sum_convexOn_Icc_vecMul_le_ergodicityCoeff`,
  `sum_convexOn_mulVec_le_ergodicityCoeff`.
- `\label{prop:divergence}` and `\label{divdef}` (lines 404–415): `klDivBase2`,
  `klDivBase2_eq_discreteKLDiv_div`, `SimilarlyOrdered`, `prop3_counterexample_fin2`,
  `prop3_counterexample_fin3`, `shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered`.

## Formalization Notes

- **Section 2, `\label{prop:divergence}` (`arXiv:2608.00594v1`, lines 404–414)**: Claims
  $H(\mathbf{q}) - H(\mathbf{p}) \ge D(\mathbf{p} \Vert \mathbf{q})$ whenever
  $\mathbf{p}, \mathbf{q} \in \mathcal{P}_n$ satisfy $\mathbf{q} \preceq \mathbf{p}$, omitting
  that $\mathbf{p}$ and $\mathbf{q}$ are similarly ordered (Ho and Verdú 2010, Theorem 3). On
  `Fin 2`, $\mathbf{p} = (2/3, 1/3)$ and $\mathbf{q} = (1/3, 2/3)$ satisfy
  $\mathbf{q} \preceq \mathbf{p}$ with $H(\mathbf{q}) - H(\mathbf{p}) = 0 < 1/3 =
  D(\mathbf{p} \Vert \mathbf{q})$ (`prop3_counterexample_fin2`), and on `Fin 3`,
  $\mathbf{p} = (1/2, 1/4, 1/4)$ and $\mathbf{q} = (1/4, 1/2, 1/4)$ satisfy
  $\mathbf{q} \preceq \mathbf{p}$ with $H(\mathbf{q}) - H(\mathbf{p}) = 0 < 1/4 =
  D(\mathbf{p} \Vert \mathbf{q})$ (`prop3_counterexample_fin3`). Assuming `SimilarlyOrdered bp bq`
  restores $\mathrm{supp}(\mathbf{p}) \subseteq \mathrm{supp}(\mathbf{q})$ and
  $D(\mathbf{p} \Vert \mathbf{q}) \le H(\mathbf{q}) - H(\mathbf{p})$
  (`shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_00594

/-! ### 1. Doubly stochastic matrices, Birkhoff/Hardy–Littlewood–Pólya, and Dobrushin bound -/

section DoublyStochasticAndErgodicity

/-- Entrywise and row/column-sum characterization of `doublyStochastic ℝ (Fin n)`:
$A_{ij} \ge 0$ for all $i, j$, $\sum_{j=1}^n A_{ij} = 1$ for all $i$, and
$\sum_{i=1}^n A_{ij} = 1$ for all $j$. -/
theorem mem_doublyStochastic_fin_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ doublyStochastic ℝ (Fin n) ↔
      (∀ i j : Fin n, 0 ≤ A i j) ∧
        (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
        (∀ j : Fin n, ∑ i : Fin n, A i j = 1) :=
  mem_doublyStochastic_iff_sum

/-- **Hardy–Littlewood–Pólya / Birkhoff majorization characterization (row-vector form)**:
$\mathbf{x} \preceq \mathbf{y}$ if and only if $\mathbf{x} = \mathbf{y} T$ for some doubly
stochastic matrix $T$. -/
theorem majorizedBy_iff_exists_doublyStochastic_vecMul {n : ℕ} (x y : Fin n → ℝ) :
    TauCeti.MajorizedBy x y ↔ ∃ T ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* T :=
  Matrix.majorizedBy_iff_exists_vecMul_doublyStochastic

/-- **Hardy–Littlewood–Pólya / Birkhoff majorization characterization (column-vector form)**:
$\mathbf{x} \preceq \mathbf{y}$ if and only if $\mathbf{x} = M \mathbf{y}$ for some doubly
stochastic matrix $M$. -/
theorem majorizedBy_iff_exists_doublyStochastic_mulVec {n : ℕ} (x y : Fin n → ℝ) :
    TauCeti.MajorizedBy x y ↔ ∃ M ∈ doublyStochastic ℝ (Fin n), x = M *ᵥ y :=
  TauCeti.majorizedBy_iff_exists_doublyStochastic

/-- Dual $\ell^1$-variation representation of Dobrushin's ergodicity coefficient
`Matrix.ergodicityCoeff` for doubly stochastic $A$:
$\lambda(A) = 1 - \frac{1}{2} \max_{j, k} \sum_{i=1}^n |A_{ji} - A_{ki}|$. -/
theorem ergodicityCoeff_eq_one_sub_half_sup_doublyStochastic {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    A.ergodicityCoeff =
      1 - (1 / 2) * Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin n × Fin n ↦ ∑ i : Fin n, |A p.1 i - A p.2 i|) :=
  Matrix.ergodicityCoeff_eq_one_sub_half_sup_of_mem_doublyStochastic hA

/-- **Marshall–Olkin ergodicity-coefficient convex bound (row-vector form on $\mathbb{R}$)**: for
$\mathbf{y} \in \mathcal{P}_n$, $\mathbf{x} = \mathbf{y} A$ with $A$ doubly stochastic, and any
convex function $\psi : \mathbb{R} \to \mathbb{R}$,
$\sum_{i=1}^n \psi(x_i) \le \lambda(A) n \psi(1 / n) + (1 - \lambda(A)) \sum_{i=1}^n \psi(y_i)$. -/
theorem sum_convexOn_vecMul_le_ergodicityCoeff {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy₀ : ∀ i : Fin n, 0 ≤ y i) (hy₁ : ∑ i : Fin n, y i = 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    ∑ i : Fin n, ψ ((y ᵥ* A) i) ≤
      A.ergodicityCoeff * (n : ℝ) * ψ (1 / (n : ℝ)) +
        (1 - A.ergodicityCoeff) * ∑ i : Fin n, ψ (y i) := by
  simpa only [Fintype.card_fin, one_div] using
    hψ.sum_vecMul_le_ergodicityCoeff_univ hA hy₀ hy₁

/-- **Marshall–Olkin ergodicity-coefficient convex bound (row-vector form on $[0, 1]$)**: version
of `sum_convexOn_vecMul_le_ergodicityCoeff` requiring convexity of $\psi$ only on $[0, 1]$. -/
theorem sum_convexOn_Icc_vecMul_le_ergodicityCoeff {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy₀ : ∀ i : Fin n, 0 ≤ y i) (hy₁ : ∑ i : Fin n, y i = 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ) :
    ∑ i : Fin n, ψ ((y ᵥ* A) i) ≤
      A.ergodicityCoeff * (n : ℝ) * ψ (1 / (n : ℝ)) +
        (1 - A.ergodicityCoeff) * ∑ i : Fin n, ψ (y i) := by
  simpa only [Fintype.card_fin, one_div] using
    hψ.sum_vecMul_le_ergodicityCoeff hA hy₀ hy₁

/-- **Marshall–Olkin ergodicity-coefficient convex bound (column-vector form)**: for
$\mathbf{y} \in \mathcal{P}_n$, $\mathbf{x} = M \mathbf{y}$ with $M$ doubly stochastic, and any
convex function $\psi : \mathbb{R} \to \mathbb{R}$,
$\sum_{i=1}^n \psi(x_i) \le \lambda(M^{\top}) n \psi(1 / n) +
(1 - \lambda(M^{\top})) \sum_{i=1}^n \psi(y_i)$. -/
theorem sum_convexOn_mulVec_le_ergodicityCoeff {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy₀ : ∀ i : Fin n, 0 ≤ y i) (hy₁ : ∑ i : Fin n, y i = 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin n))
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    ∑ i : Fin n, ψ ((M *ᵥ y) i) ≤
      Mᵀ.ergodicityCoeff * (n : ℝ) * ψ (1 / (n : ℝ)) +
        (1 - Mᵀ.ergodicityCoeff) * ∑ i : Fin n, ψ (y i) := by
  simpa only [Fintype.card_fin, one_div] using
    (hψ.subset (Set.subset_univ _) (convex_Icc 0 1)).sum_mulVec_le_ergodicityCoeff hM hy₀ hy₁

end DoublyStochasticAndErgodicity

/-! ### 2. Kullback–Leibler divergence and the repaired Ho–Verdú majorization-entropy bound -/

section KLDivergenceAndHoVerdu

/-- Base-$2$ Kullback–Leibler divergence
$D(\mathbf{p} \Vert \mathbf{q}) = \sum_{i=1}^n p_i \log_2(p_i / q_i)$. -/
def klDivBase2 {n : ℕ} (p q : Fin n → ℝ) : ℝ := ∑ i : Fin n, p i * Real.logb 2 (p i / q i)
lemma klDivBase2_def {n : ℕ} (p q : Fin n → ℝ) :
    klDivBase2 p q = ∑ i : Fin n, p i * Real.logb 2 (p i / q i) := rfl

/-- Bridge from `klDivBase2 p q` to `InformationTheory.discreteKLDiv p q`. -/
theorem klDivBase2_eq_discreteKLDiv_div {n : ℕ} (p q : Fin n → ℝ) :
    klDivBase2 p q = InformationTheory.discreteKLDiv p q / Real.log 2 := by
  rw [klDivBase2_def, InformationTheory.discreteKLDiv_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.logb, mul_div_assoc]

/-- Two tuples $\mathbf{p}, \mathbf{q} \in \mathbb{R}^n$ are *similarly ordered* if
$(p_i - p_j)(q_i - q_j) \ge 0$ for all $i, j$. -/
def SimilarlyOrdered {n : ℕ} (p q : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ (p i - p j) * (q i - q j)
@[simp, grind =] lemma similarlyOrdered_iff {n : ℕ} (p q : Fin n → ℝ) :
    SimilarlyOrdered p q ↔ ∀ i j : Fin n, 0 ≤ (p i - p j) * (q i - q j) := Iff.rfl

/-- `SimilarlyOrdered p q` coincides with Mathlib's `Monovary p q`. -/
theorem similarlyOrdered_iff_monovary {n : ℕ} (p q : Fin n → ℝ) :
    SimilarlyOrdered p q ↔ Monovary p q := by
  refine ⟨fun h i j hqj ↦ ?_, fun h i j ↦ ?_⟩
  · by_contra hpi
    rw [not_le] at hpi
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hpi) (sub_neg.mpr hqj), h i j]
  · rcases lt_trichotomy (q i) (q j) with hqj | hqj | hqj
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h hqj)) (sub_nonpos.mpr hqj.le)
    · simp [hqj]
    · exact mul_nonneg (sub_nonneg.mpr (h hqj)) (sub_nonneg.mpr hqj.le)

/-- `SimilarlyOrdered p q` holds if and only if a single permutation simultaneously sorts both
`p` and `q` in nonincreasing (`Antitone`) order. -/
theorem similarlyOrdered_iff_exists_perm_antitone {n : ℕ} (p q : Fin n → ℝ) :
    SimilarlyOrdered p q ↔ ∃ σ : Equiv.Perm (Fin n), Antitone (p ∘ σ) ∧ Antitone (q ∘ σ) := by
  refine ⟨fun hsim ↦ ?_, fun ⟨σ, hp, hq⟩ i j ↦ ?_⟩
  · let f : Fin n → ℝᵒᵈ ×ₗ ℝᵒᵈ := fun i ↦ toLex (OrderDual.toDual (p i), OrderDual.toDual (q i))
    have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
    refine ⟨Tuple.sort f, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases Prod.Lex.toLex_le_toLex.mp (hmono hab) with hlt | ⟨heq, _⟩
      · exact (OrderDual.toDual_lt_toDual.mp hlt).le
      · exact (OrderDual.toDual.injective heq).ge
    · rcases Prod.Lex.toLex_le_toLex.mp (hmono hab) with hlt | ⟨_, hqle⟩
      · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hsim (Tuple.sort f a) (Tuple.sort f b))
          (sub_pos.mpr (OrderDual.toDual_lt_toDual.mp hlt)))
      · exact OrderDual.toDual_le_toDual.mp hqle
  · rcases le_total (σ.symm i) (σ.symm j) with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (by simpa using hp hij))
        (sub_nonneg.mpr (by simpa using hq hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by simpa using hp hji))
        (sub_nonpos.mpr (by simpa using hq hji))

/-- **Counterexample to the unguarded majorization–KL divergence inequality on `Fin 2`**:
$\mathbf{p} = (2/3, 1/3)$ and $\mathbf{q} = (1/3, 2/3)$ satisfy $\mathbf{q} \preceq \mathbf{p}$
with strictly positive entries, yet
$H(\mathbf{q}) - H(\mathbf{p}) = 0 < 1/3 = D(\mathbf{p} \Vert \mathbf{q})$. -/
theorem prop3_counterexample_fin2 :
    let bp : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let bq : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    bp ∈ ProbSimplex 2 ∧ bq ∈ ProbSimplex 2 ∧ (∀ i, 0 < bp i) ∧ (∀ i, 0 < bq i) ∧
      TauCeti.MajorizedBy bq bp ∧ shannonEntropyBase2 bq - shannonEntropyBase2 bp = 0 ∧
      klDivBase2 bp bq = 1 / 3 ∧
      ¬ (klDivBase2 bp bq ≤ shannonEntropyBase2 bq - shannonEntropyBase2 bp) := by
  dsimp only
  have h0 : shannonEntropyBase2 (![1 / 3, 2 / 3] : Fin 2 → ℝ) -
      shannonEntropyBase2 (![2 / 3, 1 / 3] : Fin 2 → ℝ) = 0 := by
    simp only [shannonEntropyBase2_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hkl : klDivBase2 (![2 / 3, 1 / 3] : Fin 2 → ℝ) (![1 / 3, 2 / 3] : Fin 2 → ℝ) = 1 / 3 := by
    simp only [klDivBase2_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (2 / 3 : ℝ) / (1 / 3 : ℝ) = 2 by norm_num, show (1 / 3 : ℝ) / (2 / 3 : ℝ) = (2 : ℝ)⁻¹
      by norm_num, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; ring
  have hsim : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → (![a, b] : Fin 2 → ℝ) ∈ ProbSimplex 2 :=
    fun a b ha hb hab ↦ mem_probSimplex_iff_nonneg_sum_eq_one.mpr
      ⟨fun i ↦ by fin_cases i <;> simpa, by simpa [Fin.sum_univ_two] using hab⟩
  exact ⟨hsim _ _ (by norm_num) (by norm_num) (by norm_num),
    hsim _ _ (by norm_num) (by norm_num) (by norm_num), fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, by rw [TauCeti.majorizedBy_fin2_iff]; norm_num,
    h0, hkl, fun hle ↦ by linarith⟩

/-- **Counterexample to the unguarded majorization–KL divergence inequality on `Fin 3`**:
$\mathbf{p} = (1/2, 1/4, 1/4)$ and $\mathbf{q} = (1/4, 1/2, 1/4)$ satisfy
$\mathbf{q} \preceq \mathbf{p}$ with strictly positive entries in $\mathcal{P}_3$ ($n = 3 \ge 3$),
yet $H(\mathbf{q}) - H(\mathbf{p}) = 0 < 1/4 = D(\mathbf{p} \Vert \mathbf{q})$. -/
theorem prop3_counterexample_fin3 :
    let bp : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let bq : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    bp ∈ ProbSimplex 3 ∧ bq ∈ ProbSimplex 3 ∧ (∀ i, 0 < bp i) ∧ (∀ i, 0 < bq i) ∧
      TauCeti.MajorizedBy bq bp ∧ shannonEntropyBase2 bq - shannonEntropyBase2 bp = 0 ∧
      klDivBase2 bp bq = 1 / 4 ∧
      ¬ (klDivBase2 bp bq ≤ shannonEntropyBase2 bq - shannonEntropyBase2 bp) := by
  dsimp only
  let bp : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let bq : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hp : bp ∈ ProbSimplex 3 := mem_probSimplex_iff_nonneg_sum_eq_one.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [bp], by simp [bp, Fin.sum_univ_three]; norm_num⟩
  have hq : bq ∈ ProbSimplex 3 := mem_probSimplex_iff_nonneg_sum_eq_one.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [bq], by simp [bq, Fin.sum_univ_three]; norm_num⟩
  have hperm : bq = bp ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i; fin_cases i <;> rfl
  have hmaj : TauCeti.MajorizedBy bq bp := by
    rw [hperm]; exact (TauCeti.MajorizedBy.refl bp).comp_perm_left (Equiv.swap (0 : Fin 3) 1)
  have h0 : shannonEntropyBase2 bq - shannonEntropyBase2 bp = 0 := by
    simp only [shannonEntropyBase2_def, Fin.sum_univ_three, bp, bq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hkl : klDivBase2 bp bq = 1 / 4 := by
    simp only [klDivBase2_def, Fin.sum_univ_three, bp, bq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [show (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 by norm_num,
      show (1 / 4 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      show (1 / 4 : ℝ) / (1 / 4 : ℝ) = 1 by norm_num,
      Real.logb_inv, Real.logb_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; ring
  exact ⟨hp, hq, fun i ↦ by fin_cases i <;> norm_num [bp],
    fun i ↦ by fin_cases i <;> norm_num [bq], hmaj, h0, hkl, fun hle ↦ by linarith⟩

private lemma card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  rw [show (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]; exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma downward_closed_filter_eq {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ ⦃i j : Fin n⦄, j ≤ i → i ∈ S → j ∈ S) :
    S = Finset.univ.filter (fun i : Fin n ↦ i.val < S.card) := by
  let m : ℕ := S.card; have hcard_univ : m ≤ n := by simpa [m] using Finset.card_le_univ S
  rcases eq_or_lt_of_le hcard_univ with hm_eq | hm_lt
  · rw [Finset.eq_univ_of_card S (by simpa [m] using hm_eq)]
    ext i; simp [Finset.card_univ, Fintype.card_fin]
  · let i₀ : Fin n := ⟨m, hm_lt⟩
    have hi₀_not : i₀ ∉ S := fun hi₀ ↦ by
      have hle := Finset.card_le_card (fun j hj ↦ hdown (Fin.le_def.mpr
        (by have := (Finset.mem_filter.mp hj).2; simp only [i₀]; omega)) hi₀ :
        Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) ⊆ S)
      rw [card_filter_lt (Nat.succ_le_of_lt hm_lt)] at hle; omega
    exact Finset.eq_of_subset_of_card_le (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hge
      exact hi₀_not (hdown (Fin.le_def.mpr (by simp only [i₀]; omega)) hi))
      (by rw [card_filter_lt hm_lt.le])

private lemma abel_sum_nonneg {m : ℕ} (hm : 1 ≤ m) (d w : ℕ → ℝ)
    (hD_nonneg : ∀ k ≤ m, 0 ≤ ∑ j ∈ Finset.range k, d j)
    (hD_end : ∑ j ∈ Finset.range m, d j = 0)
    (hw_anti : ∀ k, k + 1 < m → w (k + 1) ≤ w k) :
    0 ≤ ∑ k ∈ Finset.range m, d k * w k := by
  have hab : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ∑ k ∈ Finset.range r, d k * w k = (∑ j ∈ Finset.range r, d j) * w (r - 1) +
        ∑ k ∈ Finset.range (r - 1), (∑ j ∈ Finset.range (k + 1), d j) * (w k - w (k + 1)) := by
    intro r; induction r with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ hr_le; rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
        rw [Finset.sum_range_succ, ih hr_pos (Nat.le_of_succ_le hr_le), Nat.add_sub_cancel,
          show ∑ k ∈ Finset.range r, (∑ j ∈ Finset.range (k + 1), d j) * (w k - w (k + 1)) =
            (∑ k ∈ Finset.range (r - 1), (∑ j ∈ Finset.range (k + 1), d j) * (w k - w (k + 1))) +
              (∑ j ∈ Finset.range r, d j) * (w (r - 1) - w r) by
            conv_lhs => rw [← hr_sub]
            rw [Finset.sum_range_succ, hr_sub], Finset.sum_range_succ]; ring
  rw [hab m hm le_rfl, hD_end, zero_mul, zero_add]
  refine Finset.sum_nonneg fun k hk ↦ ?_; have hk_lt : k < m - 1 := Finset.mem_range.mp hk
  exact mul_nonneg (hD_nonneg (k + 1) (by omega)) (sub_nonneg.mpr (hw_anti k (by omega)))

/-- **Repaired Ho–Verdú majorization-entropy divergence bound**: if
$\mathbf{p}, \mathbf{q} \in \mathcal{P}_n$ are similarly ordered and
$\mathbf{q} \preceq \mathbf{p}$, then
$\mathrm{supp}(\mathbf{p}) \subseteq \mathrm{supp}(\mathbf{q})$ and
$D(\mathbf{p} \Vert \mathbf{q}) \le H(\mathbf{q}) - H(\mathbf{p})$. -/
theorem shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered {n : ℕ} {bp bq : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hq : bq ∈ ProbSimplex n)
    (hmaj : TauCeti.MajorizedBy bq bp) (hsim : SimilarlyOrdered bp bq) :
    (∀ i : Fin n, bq i = 0 → bp i = 0) ∧
      klDivBase2 bp bq ≤ shannonEntropyBase2 bq - shannonEntropyBase2 bp := by
  classical
  obtain ⟨σ, hp_anti, hq_anti⟩ := (similarlyOrdered_iff_exists_perm_antitone bp bq).mp hsim
  let bp' : Fin n → ℝ := bp ∘ σ; let bq' : Fin n → ℝ := bq ∘ σ
  have hsym := TauCeti.isSymmetricSet_iff.mp (isSymmetricSet_probSimplex n)
  have hp' : bp' ∈ ProbSimplex n := hsym hp σ; have hq' : bq' ∈ ProbSimplex n := hsym hq σ
  have hmaj' : TauCeti.MajorizedBy bq' bp' := (hmaj.comp_perm_left σ).comp_perm_right σ
  have hpref_le : ∀ k : ℕ, TauCeti.prefixSum k bq' ≤ TauCeti.prefixSum k bp' := fun k ↦ by
    have h := TauCeti.weaklySubmajorizedBy_def.mp hmaj'.weaklySubmajorizedBy k
    rwa [TauCeti.decSort_eq_self_of_antitone hq_anti,
      TauCeti.decSort_eq_self_of_antitone hp_anti] at h
  have hpref_of_tail : ∀ (f : Fin n → ℝ) (k : ℕ), ∑ i, f i = 1 →
      (∀ j : Fin n, k ≤ j.val → f j = 0) → TauCeti.prefixSum k f = 1 := fun f k hf1 htail ↦ by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k) f
    rw [TauCeti.prefixSum_def, ← hf1, ← hsplit, Finset.sum_eq_zero fun j hj ↦
      htail j (not_lt.mp (Finset.mem_filter.mp hj).2), add_zero]
  have hsupp' : ∀ i : Fin n, bq' i = 0 → bp' i = 0 := fun i hqi ↦ by
    have hq_pref := hpref_of_tail bq' i.val (sum_eq_one_of_mem_probSimplex hq') fun j hij ↦
      le_antisymm ((hq_anti (Fin.le_def.mpr hij)).trans_eq hqi) (nonneg_of_mem_probSimplex hq' j)
    have hsplit_p :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < i.val) bp'
    have htail_p_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < i.val), bp' j :=
      Finset.sum_nonneg fun j _ ↦ nonneg_of_mem_probSimplex hp' j
    have hle_i := hpref_le i.val; rw [hq_pref, TauCeti.prefixSum_def] at hle_i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ nonneg_of_mem_probSimplex hp' j).mp
      (by linarith [sum_eq_one_of_mem_probSimplex hp'] :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < i.val), bp' j = 0)
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl _⟩)
  refine ⟨fun i hqi ↦ by simpa [bp'] using hsupp' (σ.symm i) (by simp [bq', hqi]), ?_⟩
  have hdiff_id : shannonEntropyBase2 bq' - shannonEntropyBase2 bp' - klDivBase2 bp' bq' =
      ∑ i : Fin n, (bp' i - bq' i) * Real.logb 2 (bq' i) := by
    rw [shannonEntropyBase2_def, shannonEntropyBase2_def, klDivBase2_def, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (bq' i) 0 with hqi | hqi
    · simp [hqi, hsupp' i hqi]
    · rcases eq_or_ne (bp' i) 0 with hpi | hpi
      · simp [hpi]
      · rw [Real.logb_div hpi hqi]; ring
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 0 < bq' i)
  have hS_eq : S = Finset.univ.filter (fun i : Fin n ↦ i.val < S.card) :=
    downward_closed_filter_eq S fun i j hji hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans_le (hq_anti hji)
  let m : ℕ := S.card; have hm_le_n : m ≤ n := by simpa [m] using Finset.card_le_univ S
  have hm_ge1 : 1 ≤ m := let ⟨i₀, hi₀⟩ := ProbabilityTheory.IsProbDist.exists_pos hq'
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hzero_ge_m : ∀ i : Fin n, m ≤ i.val → bq' i = 0 ∧ bp' i = 0 := fun i him ↦ by
    have hqi0 : bq' i = 0 := le_antisymm (not_lt.mp (by simpa [S] using
      (by rw [hS_eq]; simp [m, him] : i ∉ S))) (nonneg_of_mem_probSimplex hq' i)
    exact ⟨hqi0, hsupp' i hqi0⟩
  let d : ℕ → ℝ := fun k ↦ if hk : k < n then bp' ⟨k, hk⟩ - bq' ⟨k, hk⟩ else 0
  let w : ℕ → ℝ := fun k ↦ if hk : k < n then Real.logb 2 (bq' ⟨k, hk⟩) else 0
  have hsum_range_d : ∀ k ≤ n, ∑ j ∈ Finset.range k, d j =
      TauCeti.prefixSum k bp' - TauCeti.prefixSum k bq' := fun k hk ↦ by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← Finset.sum_sub_distrib]
    symm; refine Finset.sum_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j,
        (Finset.mem_range.mp hj).trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mp hj⟩, rfl⟩) (fun i _ ↦ by simp [d, i.isLt])
  have hw_anti : ∀ k, k + 1 < m → w (k + 1) ≤ w k := fun k hk ↦ by
    have hk1_n : k + 1 < n := hk.trans_le hm_le_n; have hk_n : k < n := Nat.lt_of_succ_lt hk1_n
    simp only [w, dite_eq_left hk1_n, dite_eq_left hk_n]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Finset.mem_filter.mp (by rw [hS_eq]; simp [m, hk] : (⟨k + 1, hk1_n⟩ : Fin n) ∈ S)).2
      (hq_anti (Fin.le_def.mpr (Nat.le_succ k)))
  have hsum_eq : ∑ i : Fin n, (bp' i - bq' i) * Real.logb 2 (bq' i) =
      ∑ k ∈ Finset.range m, d k * w k := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_eq_zero fun i hi ↦ by
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2; rw [hS_eq] at hnot
      obtain ⟨hqi0, hpi0⟩ := hzero_ge_m i (not_lt.mp (by simpa [m] using hnot))
      simp [hqi0, hpi0], zero_add, hS_eq]
    refine Finset.sum_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      (fun i _ ↦ by simp [d, w, i.isLt])
    have hk_lt : k < m := Finset.mem_range.mp hk
    exact ⟨⟨k, hk_lt.trans_le hm_le_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
  have hnonneg : 0 ≤ shannonEntropyBase2 bq' - shannonEntropyBase2 bp' - klDivBase2 bp' bq' := by
    rw [hdiff_id, hsum_eq]; exact abel_sum_nonneg hm_ge1 d w
      (fun k hk ↦ by rw [hsum_range_d k (hk.trans hm_le_n)]; exact sub_nonneg.mpr (hpref_le k))
      (by rw [hsum_range_d m hm_le_n, hpref_of_tail bq' m (sum_eq_one_of_mem_probSimplex hq')
        fun j hj ↦ (hzero_ge_m j hj).1, hpref_of_tail bp' m (sum_eq_one_of_mem_probSimplex hp')
        fun j hj ↦ (hzero_ge_m j hj).2, sub_self]) hw_anti
  have hperm : ∀ f : Fin n → ℝ, shannonEntropyBase2 (f ∘ σ) = shannonEntropyBase2 f := fun f ↦ by
    rw [shannonEntropyBase2_def, shannonEntropyBase2_def]; congr 1
    exact Equiv.sum_comp σ fun i ↦ f i * Real.logb 2 (f i)
  have hperm_kl : klDivBase2 bp' bq' = klDivBase2 bp bq := by
    rw [klDivBase2_def, klDivBase2_def]
    exact Equiv.sum_comp σ fun i ↦ bp i * Real.logb 2 (bp i / bq i)
  have hbp := hperm bp; have hbq := hperm bq; dsimp only [bp', bq'] at hnonneg hperm_kl; linarith

end KLDivergenceAndHoVerdu

end Papers.arxiv_2608_00594
end
