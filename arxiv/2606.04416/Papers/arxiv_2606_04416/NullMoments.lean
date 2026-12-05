module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_04416.RosenbaumModel

/-!
# Null Expectation, Covariance Matrix, Positive Semidefiniteness, and Concavity

Formalization of the conditional null expectation vector $\boldsymbol{\mu}(\boldsymbol{\varrho})$,
null covariance matrix $\boldsymbol{\Sigma}(\boldsymbol{\varrho})$, exact moment identities under
product randomization laws, positive semidefiniteness, and concavity of the quadratic form
$\boldsymbol{\varrho} \mapsto B^\top \boldsymbol{\Sigma}(\boldsymbol{\varrho}) B$ from Section 3.2
(`\eqref{expectation-covariance}`) and Appendix B of Bekerman, Mehta, Hasson, Robinson, Small, and
Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Null mean and covariance** (`nullMean`, `nullCov`, `quadFormCov`, `quadFormCov_eq_sum_variance`,
  `expectation_sumStatistic_eq_nullMean`, `covariance_sumStatistic_eq_nullCov`): exact first and
  second moments of `sumStatistic` under product assignment distributions.
- **Symmetry, positive semidefiniteness, and scaling** (`nullCov_symm`, `nullCov_isSymm`,
  `quadFormCov_nonneg`, `posSemidef_nullCov`, `quadFormCov_zero_right`, `quadFormCov_smul_right`,
  `quadFormCov_convex_comb`, `nullMean_convex_comb`): matrix symmetry, positive semidefiniteness,
  homogeneity, and convex-combination identities.
- **Concavity and continuity** (`concaveOn_quadFormCov`,
  `concaveOn_quadFormCov_sensitivityPolyhedron`, `continuous_nullMean`, `continuous_quadFormCov`):
  concavity of $\boldsymbol{\varrho} \mapsto B^\top \boldsymbol{\Sigma}(\boldsymbol{\varrho}) B$ on
  $\mathcal{P}_\Gamma$ and continuity of $\boldsymbol{\mu}$ and $\boldsymbol{\Sigma}$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 3.2
  (`subsec:weighted-stats`, `\eqref{expectation-covariance}`, lines 257--272) and Appendix B
  (lines 878--886, 962--966): `nullMean`, `nullCov`, `quadFormCov`, `quadFormCov_eq_sum_variance`,
  `expectation_sumStatistic_eq_nullMean`, `covariance_sumStatistic_eq_nullCov`, `nullCov_symm`,
  `quadFormCov_nonneg`, `posSemidef_nullCov`, `concaveOn_quadFormCov`,
  `concaveOn_quadFormCov_sensitivityPolyhedron`, `continuous_nullMean`, `continuous_quadFormCov`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

open Finset
open scoped BigOperators Matrix

@[expose] public section

private lemma continuous_sum_finset_moments {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma piLp_sum_apply {ι K : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ K) (k : K) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_prod_treatedIndex_moments {I : ℕ} {n : Fin I → ℕ}
    (g : ∀ i : Fin I, Fin (n i) → ℝ) :
    (∑ z : MatchedAssignment I n, ∏ i : Fin I, g i (treatedIndex z i)) =
      ∏ i : Fin I, ∑ j : Fin (n i), g i j := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (matchedAssignmentEquiv I n)
    (fun z : MatchedAssignment I n ↦ ∏ i : Fin I, g i (treatedIndex z i))
    (fun f : (i : Fin I) → Fin (n i) ↦ ∏ i : Fin I, g i (f i))
    fun _ ↦ by simp only [matchedAssignmentEquiv_apply]

section NullMomentsAndConcavity

variable {I K : ℕ} {n : Fin I → ℕ}

/-- Null expectation vector `\boldsymbol{\mu}(\boldsymbol{\varrho}) \in \mathbb{R}^K` of the
sum statistic `T`, with `k`-th coordinate `\sum_{i=1}^I \sum_{j=1}^{n_i} q_{ijk} \varrho_{ij}`. -/
def nullMean (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm fun k ↦ ∑ i : Fin I, ∑ j : Fin (n i), q i j k * ϱ i j

/-- Definitional equality for `nullMean`. -/
theorem nullMean_def (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    nullMean q ϱ =
      (WithLp.equiv 2 (Fin K → ℝ)).symm fun k ↦ ∑ i : Fin I, ∑ j : Fin (n i), q i j k * ϱ i j :=
  rfl

@[simp, grind =]
theorem nullMean_apply (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (k : Fin K) :
    nullMean q ϱ k = ∑ i : Fin I, ∑ j : Fin (n i), q i j k * ϱ i j := rfl

/-- Linearity of `nullMean` with respect to linear combinations `a • ϱ₁ + b • ϱ₂`. -/
theorem nullMean_convex_comb (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ₁ ϱ₂ : ∀ i : Fin I, Fin (n i) → ℝ) (a b : ℝ) :
    nullMean q (a • ϱ₁ + b • ϱ₂) = a • nullMean q ϱ₁ + b • nullMean q ϱ₂ := by
  ext k
  simp only [nullMean_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Null covariance matrix `\boldsymbol{\Sigma}(\boldsymbol{\varrho}) \in \mathbb{R}^{K \times K}`
with `(k, l)` entry
`\sum_i (\sum_j q_{ijk} q_{ijl} \varrho_{ij} -`
`(\sum_j q_{ijk} \varrho_{ij})(\sum_j q_{ijl} \varrho_{ij}))`. -/
def nullCov (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l ↦
    ∑ i : Fin I,
      ((∑ j : Fin (n i), q i j k * q i j l * ϱ i j) -
        (∑ j : Fin (n i), q i j k * ϱ i j) * (∑ j : Fin (n i), q i j l * ϱ i j))

/-- Definitional equality for `nullCov`. -/
theorem nullCov_def (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    nullCov q ϱ =
      Matrix.of fun k l ↦
        ∑ i : Fin I,
          ((∑ j : Fin (n i), q i j k * q i j l * ϱ i j) -
            (∑ j : Fin (n i), q i j k * ϱ i j) * (∑ j : Fin (n i), q i j l * ϱ i j)) :=
  rfl

@[simp, grind =]
theorem nullCov_apply (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (k l : Fin K) :
    nullCov q ϱ k l =
      ∑ i : Fin I,
        ((∑ j : Fin (n i), q i j k * q i j l * ϱ i j) -
          (∑ j : Fin (n i), q i j k * ϱ i j) * (∑ j : Fin (n i), q i j l * ϱ i j)) :=
  rfl

/-- Quadratic form `B^\top \boldsymbol{\Sigma}(\boldsymbol{\varrho}) B` of the null covariance
matrix evaluated at `B : EuclideanSpace ℝ (Fin K)`. -/
def quadFormCov (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (B : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ k : Fin K, ∑ l : Fin K, B k * nullCov q ϱ k l * B l

/-- Definitional equality for `quadFormCov`. -/
theorem quadFormCov_def (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (B : EuclideanSpace ℝ (Fin K)) :
    quadFormCov q ϱ B = ∑ k : Fin K, ∑ l : Fin K, B k * nullCov q ϱ k l * B l := rfl

/-- Matrix dot-product representation of `quadFormCov`:
`quadFormCov q ϱ B = dotProduct (WithLp.ofLp B) (nullCov q ϱ *ᵥ WithLp.ofLp B)`. -/
theorem quadFormCov_eq_dotProduct (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (B : EuclideanSpace ℝ (Fin K)) :
    quadFormCov q ϱ B = dotProduct (WithLp.ofLp B) (nullCov q ϱ *ᵥ WithLp.ofLp B) := by
  rw [quadFormCov_def, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (∑ l : Fin K, B k * nullCov q ϱ k l * B l) = B k * ((nullCov q ϱ) k ⬝ᵥ WithLp.ofLp B)
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ mul_assoc (B.ofLp k) (nullCov q ϱ k l) (B.ofLp l)

/-- Stratum-wise variance decomposition of `B^\top \boldsymbol{\Sigma}(\boldsymbol{\varrho}) B`:
`\sum_{i=1}^I (\sum_{j=1}^{n_i} \varrho_{ij} a_{ij}^2 - (\sum_{j=1}^{n_i} \varrho_{ij} a_{ij})^2)`
where `a_{ij} = \sum_{k=1}^K B_k q_{ijk}`. -/
theorem quadFormCov_eq_sum_variance (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (B : EuclideanSpace ℝ (Fin K)) :
    quadFormCov q ϱ B =
      ∑ i : Fin I,
        (∑ j : Fin (n i), ϱ i j * (∑ k : Fin K, B k * q i j k) ^ 2 -
          (∑ j : Fin (n i), ϱ i j * (∑ k : Fin K, B k * q i j k)) ^ 2) := by
  rw [quadFormCov_def]
  simp_rw [nullCov_apply]
  have hterm : ∀ k l : Fin K,
      B k * (∑ i : Fin I, ((∑ j : Fin (n i), q i j k * q i j l * ϱ i j) -
        (∑ j : Fin (n i), q i j k * ϱ i j) * (∑ j : Fin (n i), q i j l * ϱ i j))) * B l =
      ∑ i : Fin I, (B k * (∑ j : Fin (n i), q i j k * q i j l * ϱ i j) * B l -
        (B k * ∑ j : Fin (n i), q i j k * ϱ i j) * (B l * ∑ j : Fin (n i), q i j l * ϱ i j)) :=
    fun k l ↦ by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · have h1 : ∀ k l : Fin K,
        B k * (∑ j : Fin (n i), q i j k * q i j l * ϱ i j) * B l =
        ∑ j : Fin (n i), ϱ i j * ((B k * q i j k) * (B l * q i j l)) := fun k l ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  · have hlin : ∀ k : Fin K,
        B k * ∑ j : Fin (n i), q i j k * ϱ i j =
        ∑ j : Fin (n i), ϱ i j * (B k * q i j k) := fun k ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsq : ∀ F : Fin K → ℝ,
        (∑ k : Fin K, ∑ l : Fin K, F k * F l) = (∑ k : Fin K, F k) ^ 2 := fun F ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hlin]
    rw [Finset.sum_comm, hsq (fun k ↦ ∑ j : Fin (n i), ϱ i j * (B k * q i j k)), Finset.sum_comm]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm)

/-- At `B = 0`, `quadFormCov q ϱ 0` vanishes. -/
@[simp]
theorem quadFormCov_zero_right (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    quadFormCov q ϱ 0 = 0 := by
  rw [quadFormCov_eq_sum_variance]; simp

/-- Quadratic homogeneity of `quadFormCov` in its direction argument:
`quadFormCov q ϱ (c • w) = c ^ 2 * quadFormCov q ϱ w`. -/
theorem quadFormCov_smul_right (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin K)) :
    quadFormCov q ϱ (c • w) = c ^ 2 * quadFormCov q ϱ w := by
  rw [quadFormCov_eq_sum_variance, quadFormCov_eq_sum_variance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hin : ∀ j : Fin (n i),
      (∑ k : Fin K, (c • w) k * q i j k) = c * ∑ k : Fin K, w k * q i j k := fun j ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  simp_rw [hin]
  have h1 : (∑ j : Fin (n i), ϱ i j * (c * ∑ k : Fin K, w k * q i j k) ^ 2) =
      c ^ 2 * ∑ j : Fin (n i), ϱ i j * (∑ k : Fin K, w k * q i j k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : Fin (n i), ϱ i j * (c * ∑ k : Fin K, w k * q i j k)) ^ 2 =
      c ^ 2 * (∑ j : Fin (n i), ϱ i j * (∑ k : Fin K, w k * q i j k)) ^ 2 := by
    have hlin : (∑ j : Fin (n i), ϱ i j * (c * ∑ k : Fin K, w k * q i j k)) =
        c * ∑ j : Fin (n i), ϱ i j * (∑ k : Fin K, w k * q i j k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, mul_pow]
  rw [h1, h2, mul_sub]

/-- Algebraic convex-combination identity for `quadFormCov` in its direction argument when
`a + b = 1`. -/
theorem quadFormCov_convex_comb (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (B₁ B₂ : EuclideanSpace ℝ (Fin K))
    {a b : ℝ} (hab : a + b = 1) :
    a * quadFormCov q ϱ B₁ + b * quadFormCov q ϱ B₂ -
        quadFormCov q ϱ (a • B₁ + b • B₂) =
      a * b * quadFormCov q ϱ (B₁ - B₂) := by
  rw [quadFormCov_eq_sum_variance, quadFormCov_eq_sum_variance,
    quadFormCov_eq_sum_variance, quadFormCov_eq_sum_variance]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u : Fin (n i) → ℝ := fun j ↦ ∑ k : Fin K, B₁ k * q i j k
  let v : Fin (n i) → ℝ := fun j ↦ ∑ k : Fin K, B₂ k * q i j k
  have huv_add : ∀ j : Fin (n i),
      (∑ k : Fin K, (a • B₁ + b • B₂) k * q i j k) = a * u j + b * v j := fun j ↦ by
    simp only [u, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
  have huv_sub : ∀ j : Fin (n i),
      (∑ k : Fin K, (B₁ - B₂) k * q i j k) = u j - v j := fun j ↦ by
    simp only [u, v, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  change a * (∑ j, ϱ i j * u j ^ 2 - (∑ j, ϱ i j * u j) ^ 2) +
      b * (∑ j, ϱ i j * v j ^ 2 - (∑ j, ϱ i j * v j) ^ 2) -
      (∑ j, ϱ i j * (∑ k, (a • B₁ + b • B₂) k * q i j k) ^ 2 -
        (∑ j, ϱ i j * (∑ k, (a • B₁ + b • B₂) k * q i j k)) ^ 2) =
    a * b * (∑ j, ϱ i j * (∑ k, (B₁ - B₂) k * q i j k) ^ 2 -
      (∑ j, ϱ i j * (∑ k, (B₁ - B₂) k * q i j k)) ^ 2)
  simp_rw [huv_add, huv_sub]
  let U : ℝ := ∑ j : Fin (n i), ϱ i j * u j
  let V : ℝ := ∑ j : Fin (n i), ϱ i j * v j
  have hmean_add : (∑ j : Fin (n i), ϱ i j * (a * u j + b * v j)) = a * U + b * V := by
    simp only [U, V, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmean_sub : (∑ j : Fin (n i), ϱ i j * (u j - v j)) = U - V := by
    simp only [U, V, mul_sub, Finset.sum_sub_distrib]
  rw [hmean_add, hmean_sub]
  have hquad :
      (a * ∑ j : Fin (n i), ϱ i j * u j ^ 2) + (b * ∑ j : Fin (n i), ϱ i j * v j ^ 2) -
          (∑ j : Fin (n i), ϱ i j * (a * u j + b * v j) ^ 2) =
        a * b * ∑ j : Fin (n i), ϱ i j * (u j - v j) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : a * (ϱ i j * u j ^ 2) + b * (ϱ i j * v j ^ 2) -
          ϱ i j * (a * u j + b * v j) ^ 2 =
        ϱ i j * (a * (1 - a) * u j ^ 2 + b * (1 - b) * v j ^ 2 -
          2 * a * b * u j * v j) := by ring
    rw [h1, (by linarith : (1 : ℝ) - a = b), (by linarith : (1 : ℝ) - b = a)]
    ring
  have hlin_sq :
      a * U ^ 2 + b * V ^ 2 - (a * U + b * V) ^ 2 = a * b * (U - V) ^ 2 := by
    have h1 : a * U ^ 2 + b * V ^ 2 - (a * U + b * V) ^ 2 =
        a * (1 - a) * U ^ 2 + b * (1 - b) * V ^ 2 - 2 * a * b * U * V := by ring
    rw [h1, (by linarith : (1 : ℝ) - a = b), (by linarith : (1 : ℝ) - b = a)]
    ring
  change (a * ((∑ j : Fin (n i), ϱ i j * u j ^ 2) - U ^ 2) +
      b * ((∑ j : Fin (n i), ϱ i j * v j ^ 2) - V ^ 2)) -
      ((∑ j : Fin (n i), ϱ i j * (a * u j + b * v j) ^ 2) - (a * U + b * V) ^ 2) =
    a * b * ((∑ j : Fin (n i), ϱ i j * (u j - v j) ^ 2) - (U - V) ^ 2)
  linarith [hquad, hlin_sq]

/-- Coordinatewise expectation of `sumStatistic q` under the product assignment law `\pi(\varrho)`
equals `nullMean q \varrho` whenever `\forall i, \sum_j \varrho_{ij} = 1`. -/
theorem expectation_sumStatistic_coord_eq_nullMean
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ} (hsum : ∀ i, ∑ j, ϱ i j = 1) (k : Fin K) :
    ∑ z : MatchedAssignment I n,
      (∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j) * sumStatistic q z k =
        nullMean q ϱ k := by
  simp_rw [sumStatistic_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : (∑ z : MatchedAssignment I n,
      (∏ i' : Fin I, ∑ j' : Fin (n i'), z i' j' * ϱ i' j') * (z i j * q i j k)) =
      (∑ z : MatchedAssignment I n, z i j * productAssignmentProb ϱ z) * q i j k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [productAssignmentProb_apply]; ring
  rw [hpull, sum_mul_productAssignmentProb_eq hsum i j, mul_comm]

/-- Vector expectation of `sumStatistic q` under the product assignment law `\pi(\varrho)` equals
`nullMean q \varrho` whenever `\forall i, \sum_j \varrho_{ij} = 1`. -/
theorem expectation_sumStatistic_eq_nullMean
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ} (hsum : ∀ i, ∑ j, ϱ i j = 1) :
    ∑ z : MatchedAssignment I n,
      (∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j) • sumStatistic q z =
        nullMean q ϱ := by
  ext k; rw [piLp_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
  exact expectation_sumStatistic_coord_eq_nullMean q hsum k

private lemma sum_mul_mul_productAssignmentProb_eq {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hsum : ∀ i, ∑ j, ϱ i j = 1) (i₁ : Fin I) (j₁ : Fin (n i₁))
    (i₂ : Fin I) (j₂ : Fin (n i₂)) :
    ∑ z : MatchedAssignment I n,
      z i₁ j₁ * z i₂ j₂ * productAssignmentProb ϱ z =
        if h : i₁ = i₂ then (if j₁ = h ▸ j₂ then ϱ i₁ j₁ else 0) else ϱ i₁ j₁ * ϱ i₂ j₂ := by
  classical
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceDIte]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      have hself : ∀ z : MatchedAssignment I n,
          z i₁ j₁ * z i₁ j₁ * productAssignmentProb ϱ z = z i₁ j₁ * productAssignmentProb ϱ z :=
        fun z ↦ by rw [z.apply_mul_self]
      simp_rw [hself]; exact sum_mul_productAssignmentProb_eq hsum i₁ j₁
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [z.apply_mul_eq_zero_of_ne hj, zero_mul]
  · simp only [hi, ↓reduceDIte]
    let f1 : ∀ i' : Fin I, Fin (n i') → ℝ :=
      fun i' j' ↦ if h1 : i' = i₁ then (if j' = h1 ▸ j₁ then 1 else 0) else 1
    let f2 : ∀ i' : Fin I, Fin (n i') → ℝ :=
      fun i' j' ↦ if h2 : i' = i₂ then (if j' = h2 ▸ j₂ then 1 else 0) else 1
    let g : ∀ i' : Fin I, Fin (n i') → ℝ := fun i' j' ↦ f1 i' j' * f2 i' j' * ϱ i' j'
    have hterm : ∀ z : MatchedAssignment I n,
        z i₁ j₁ * z i₂ j₂ * productAssignmentProb ϱ z =
          ∏ i' : Fin I, g i' (treatedIndex z i') := by
      intro z
      simp_rw [g, Finset.prod_mul_distrib]
      have hpick : ∀ (i₀ : Fin I) (j₀ : Fin (n i₀)),
          (∏ i' : Fin I,
            if h : i' = i₀ then (if treatedIndex z i' = h ▸ j₀ then (1 : ℝ) else 0) else 1) =
          z i₀ j₀ := fun i₀ j₀ ↦ by
        rw [Finset.prod_eq_single i₀]
        · by_cases h : treatedIndex z i₀ = j₀
          · simp [h, (eq_one_iff_treatedIndex z i₀ j₀).mpr h.symm]
          · simp [h, eq_zero_of_ne_treatedIndex z (Ne.symm h)]
        · intro i' _ hi'; simp [hi']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
      rw [hpick i₁ j₁, hpick i₂ j₂, productAssignmentProb_eq_prod_treatedIndex]
    simp_rw [hterm, sum_prod_treatedIndex_moments]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi2_mem]
    have hg1 : ∑ j' : Fin (n i₁), g i₁ j' = ϱ i₁ j₁ := by simp [g, f1, f2, hi]
    have hg2 : ∑ j' : Fin (n i₂), g i₂ j' = ϱ i₂ j₂ := by simp [g, f1, f2, Ne.symm hi]
    have hgrest : ∏ i' ∈ (Finset.univ.erase i₁).erase i₂, ∑ j' : Fin (n i'), g i' j' = 1 := by
      refine Finset.prod_eq_one fun i' hi' ↦ ?_
      have hi'2 : i' ≠ i₂ := (Finset.mem_erase.mp hi').1
      have hi'1 : i' ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
      have hrow : ∑ j' : Fin (n i'), g i' j' = ∑ j' : Fin (n i'), ϱ i' j' :=
        Finset.sum_congr rfl fun j' _ ↦ by simp [g, f1, f2, hi'1, hi'2]
      rw [hrow, hsum i']
    rw [hg1, hg2, hgrest, mul_one]

/-- Covariance between coordinates `k` and `l` of `sumStatistic q` under the product assignment
law `\pi(\varrho)` equals `nullCov q \varrho k l` whenever `\forall i, \sum_j \varrho_{ij} = 1`. -/
theorem covariance_sumStatistic_eq_nullCov
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ} (hsum : ∀ i, ∑ j, ϱ i j = 1) (k l : Fin K) :
    ∑ z : MatchedAssignment I n,
      (∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j) *
        (sumStatistic q z k - nullMean q ϱ k) *
        (sumStatistic q z l - nullMean q ϱ l) =
        nullCov q ϱ k l := by
  have h1 : (∑ z : MatchedAssignment I n, productAssignmentProb ϱ z) = 1 :=
    sum_productAssignmentProb_eq_one hsum
  have hk : (∑ z : MatchedAssignment I n, productAssignmentProb ϱ z * sumStatistic q z k) =
      nullMean q ϱ k := by
    simpa [productAssignmentProb_apply] using expectation_sumStatistic_coord_eq_nullMean q hsum k
  have hl : (∑ z : MatchedAssignment I n, productAssignmentProb ϱ z * sumStatistic q z l) =
      nullMean q ϱ l := by
    simpa [productAssignmentProb_apply] using expectation_sumStatistic_coord_eq_nullMean q hsum l
  have hcenter :
      (∑ z : MatchedAssignment I n,
        (∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j) *
          (sumStatistic q z k - nullMean q ϱ k) *
          (sumStatistic q z l - nullMean q ϱ l)) =
      (∑ z : MatchedAssignment I n,
        productAssignmentProb ϱ z * sumStatistic q z k * sumStatistic q z l) -
        nullMean q ϱ k * nullMean q ϱ l := by
    have hexp : ∀ z : MatchedAssignment I n,
        (∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j) *
          (sumStatistic q z k - nullMean q ϱ k) *
          (sumStatistic q z l - nullMean q ϱ l) =
        productAssignmentProb ϱ z * sumStatistic q z k * sumStatistic q z l -
          nullMean q ϱ l * (productAssignmentProb ϱ z * sumStatistic q z k) -
          nullMean q ϱ k * (productAssignmentProb ϱ z * sumStatistic q z l) +
          nullMean q ϱ k * nullMean q ϱ l * productAssignmentProb ϱ z := fun z ↦ by
      rw [productAssignmentProb_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hk, hl]
    ring
  have hcross :
      (∑ z : MatchedAssignment I n,
        productAssignmentProb ϱ z * sumStatistic q z k * sumStatistic q z l) =
      ∑ i₁ : Fin I,
        ((∑ j₁ : Fin (n i₁), q i₁ j₁ k * q i₁ j₁ l * ϱ i₁ j₁) +
          ∑ i₂ ∈ Finset.univ.erase i₁,
            (∑ j₁ : Fin (n i₁), q i₁ j₁ k * ϱ i₁ j₁) *
              (∑ j₂ : Fin (n i₂), q i₂ j₂ l * ϱ i₂ j₂)) := by
    have hexpand : ∀ z : MatchedAssignment I n,
        productAssignmentProb ϱ z * sumStatistic q z k * sumStatistic q z l =
        ∑ i₁ : Fin I, ∑ j₁ : Fin (n i₁), ∑ i₂ : Fin I, ∑ j₂ : Fin (n i₂),
          (q i₁ j₁ k * q i₂ j₂ l) * (z i₁ j₁ * z i₂ j₂ * productAssignmentProb ϱ z) := fun z ↦ by
      have hP : productAssignmentProb ϱ z * sumStatistic q z k =
          ∑ i₁ : Fin I, ∑ j₁ : Fin (n i₁), productAssignmentProb ϱ z * (z i₁ j₁ * q i₁ j₁ k) := by
        rw [sumStatistic_apply]; simp_rw [Finset.mul_sum]
      rw [hP, sumStatistic_apply q z l]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
        Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]; arg 2; ext i₂; rw [Finset.sum_comm]
    have hswap :
        (∑ j₁ : Fin (n i₁), ∑ i₂ : Fin I, ∑ j₂ : Fin (n i₂), ∑ z : MatchedAssignment I n,
          (q i₁ j₁ k * q i₂ j₂ l) * (z i₁ j₁ * z i₂ j₂ * productAssignmentProb ϱ z)) =
        ∑ i₂ : Fin I, ∑ j₁ : Fin (n i₁), ∑ j₂ : Fin (n i₂),
          (q i₁ j₁ k * q i₂ j₂ l) *
            (∑ z : MatchedAssignment I n, z i₁ j₁ * z i₂ j₂ * productAssignmentProb ϱ z) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
        Finset.sum_congr rfl fun j₂ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp_rw [sum_mul_mul_productAssignmentProb_eq hsum i₁ _ i₁ _]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hj; simp [hj.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
      have hne : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
      simp_rw [sum_mul_mul_productAssignmentProb_eq hsum i₁ _ i₂ _, dite_eq_right hne]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  have hmean_prod :
      nullMean q ϱ k * nullMean q ϱ l =
      ∑ i₁ : Fin I,
        ((∑ j₁ : Fin (n i₁), q i₁ j₁ k * ϱ i₁ j₁) * (∑ j₁ : Fin (n i₁), q i₁ j₁ l * ϱ i₁ j₁) +
          ∑ i₂ ∈ Finset.univ.erase i₁,
            (∑ j₁ : Fin (n i₁), q i₁ j₁ k * ϱ i₁ j₁) *
              (∑ j₂ : Fin (n i₂), q i₂ j₂ l * ϱ i₂ j₂)) := by
    simp only [nullMean_apply]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i₁ _ ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
  rw [hcenter, hcross, hmean_prod, ← Finset.sum_sub_distrib, nullCov_apply]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by ring

/-- Symmetry of the null covariance matrix: `nullCov q ϱ k l = nullCov q ϱ l k`. -/
theorem nullCov_symm (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (k l : Fin K) :
    nullCov q ϱ k l = nullCov q ϱ l k := by
  simp only [nullCov_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun j _ ↦ show q i j k * q i j l * ϱ i j =
      q i j l * q i j k * ϱ i j by ring), mul_comm (∑ j : Fin (n i), q i j k * ϱ i j)]

/-- `nullCov q ϱ` is symmetric as a matrix (`(nullCov q ϱ).IsSymm`). -/
theorem nullCov_isSymm (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) : (nullCov q ϱ).IsSymm := by
  ext k l; exact nullCov_symm q ϱ l k

/-- Positive semidefiniteness of the quadratic form: whenever `\forall i, \sum_j \varrho_{ij} = 1`
and `\forall i j, 0 \le \varrho_{ij}`, we have `0 \le quadFormCov q \varrho B` for every `B`. -/
theorem quadFormCov_nonneg (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ} (hsum : ∀ i, ∑ j, ϱ i j = 1)
    (hnonneg : ∀ i j, 0 ≤ ϱ i j) (B : EuclideanSpace ℝ (Fin K)) :
    0 ≤ quadFormCov q ϱ B := by
  rw [quadFormCov_eq_sum_variance]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let a : Fin (n i) → ℝ := fun j ↦ ∑ k : Fin K, B k * q i j k
  let abar : ℝ := ∑ j : Fin (n i), ϱ i j * a j
  have hvar : (∑ j : Fin (n i), ϱ i j * (a j - abar) ^ 2) =
      (∑ j : Fin (n i), ϱ i j * a j ^ 2) - abar ^ 2 := by
    have hexp : ∀ j : Fin (n i), ϱ i j * (a j - abar) ^ 2 =
        ϱ i j * a j ^ 2 - 2 * abar * (ϱ i j * a j) + abar ^ 2 * ϱ i j := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum i]
    change (∑ j : Fin (n i), ϱ i j * a j ^ 2) - 2 * abar * abar + abar ^ 2 * 1 =
      (∑ j : Fin (n i), ϱ i j * a j ^ 2) - abar ^ 2
    ring
  rw [← hvar]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg i j) (sq_nonneg _)

/-- Matrix positive semidefiniteness `(nullCov q ϱ).PosSemidef` under stratum-wise probability
weights (`∀ i, ∑ j, ϱ i j = 1` and `∀ i j, 0 ≤ ϱ i j`). -/
theorem posSemidef_nullCov (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ} (hsum : ∀ i, ∑ j, ϱ i j = 1)
    (hnonneg : ∀ i j, 0 ≤ ϱ i j) : (nullCov q ϱ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext k l; exact nullCov_symm q ϱ l k,
    fun x ↦ ?_⟩
  let B : EuclideanSpace ℝ (Fin K) := (WithLp.equiv 2 (Fin K → ℝ)).symm x
  have hB : WithLp.ofLp B = x := rfl
  rw [star_trivial, ← hB, ← quadFormCov_eq_dotProduct]; exact quadFormCov_nonneg q hsum hnonneg B

/-- Convexity of the stratum-wise sum-to-one affine subspace `{ϱ | ∀ i, ∑ j, ϱ i j = 1}`. -/
theorem convex_sum_eq_one_set (I : ℕ) (n : Fin I → ℕ) :
    Convex ℝ {ϱ : ∀ i : Fin I, Fin (n i) → ℝ | ∀ i, ∑ j, ϱ i j = 1} := by
  intro ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b _ _ hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hϱ₁ i, hϱ₂ i, mul_one, hab]

/-- Cohen et al. Lemma 1: for any fixed `B : EuclideanSpace ℝ (Fin K)`, the covariance quadratic
form `\varrho \mapsto B^\top \boldsymbol{\Sigma}(\boldsymbol{\varrho}) B` is concave on the
stratum-wise probability simplex `{ϱ | ∀ i, ∑ j, ϱ i j = 1}`. -/
theorem concaveOn_quadFormCov (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (B : EuclideanSpace ℝ (Fin K)) :
    ConcaveOn ℝ {ϱ : ∀ i : Fin I, Fin (n i) → ℝ | ∀ i, ∑ j, ϱ i j = 1}
      (fun ϱ ↦ quadFormCov q ϱ B) := by
  refine ⟨convex_sum_eq_one_set I n, fun ϱ₁ _ ϱ₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [quadFormCov_eq_sum_variance, quadFormCov_eq_sum_variance, quadFormCov_eq_sum_variance]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let L : (∀ i' : Fin I, Fin (n i') → ℝ) → ℝ :=
    fun ϱ' ↦ ∑ j : Fin (n i), ∑ k : Fin K, ϱ' i j * (B k * q i j k)
  let Q : (∀ i' : Fin I, Fin (n i') → ℝ) → ℝ :=
    fun ϱ' ↦ ∑ j : Fin (n i), ϱ' i j * (∑ k : Fin K, B k * q i j k) ^ 2
  have hQ : Q (a • ϱ₁ + b • ϱ₂) = a * Q ϱ₁ + b * Q ϱ₂ := by
    simp only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hL : L (a • ϱ₁ + b • ϱ₂) = a * L ϱ₁ + b * L ϱ₂ := by
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  change a * (Q ϱ₁ - L ϱ₁ ^ 2) + b * (Q ϱ₂ - L ϱ₂ ^ 2) ≤
    Q (a • ϱ₁ + b • ϱ₂) - L (a • ϱ₁ + b • ϱ₂) ^ 2
  rw [hQ, hL, ← sub_nonneg]
  have hid :
      (a * Q ϱ₁ + b * Q ϱ₂ - (a * L ϱ₁ + b * L ϱ₂) ^ 2) -
        (a * (Q ϱ₁ - L ϱ₁ ^ 2) + b * (Q ϱ₂ - L ϱ₂ ^ 2)) =
      a * b * (L ϱ₁ - L ϱ₂) ^ 2 := by
    have h1 : (a * Q ϱ₁ + b * Q ϱ₂ - (a * L ϱ₁ + b * L ϱ₂) ^ 2) -
        (a * (Q ϱ₁ - L ϱ₁ ^ 2) + b * (Q ϱ₂ - L ϱ₂ ^ 2)) =
        a * (1 - a) * L ϱ₁ ^ 2 + b * (1 - b) * L ϱ₂ ^ 2 - 2 * a * b * L ϱ₁ * L ϱ₂ := by ring
    rw [h1, (by linarith : (1 : ℝ) - a = b), (by linarith : (1 : ℝ) - b = a)]; ring
  rw [hid]; exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)

/-- Concavity of `\varrho \mapsto B^\top \boldsymbol{\Sigma}(\boldsymbol{\varrho}) B` on the
Rosenbaum sensitivity polyhedron `sensitivityPolyhedron I n Γ`. -/
theorem concaveOn_quadFormCov_sensitivityPolyhedron
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ) (Γ : ℝ) (B : EuclideanSpace ℝ (Fin K)) :
    ConcaveOn ℝ (sensitivityPolyhedron I n Γ) (fun ϱ ↦ quadFormCov q ϱ B) :=
  (concaveOn_quadFormCov q B).subset (fun _ hϱ ↦ hϱ.1) (convex_sensitivityPolyhedron Γ)

/-- Continuity of the null expectation map `\mu(\varrho)`. -/
theorem continuous_nullMean (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ) : Continuous (nullMean q) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).comp (continuous_pi fun k ↦
    continuous_sum_finset_moments Finset.univ fun i _ ↦
      continuous_sum_finset_moments Finset.univ fun j _ ↦
        (continuous_const (y := q i j k)).mul ((continuous_apply j).comp (continuous_apply i)))

/-- Continuity of the covariance quadratic form `B^\top \Sigma(\varrho) B`. -/
theorem continuous_quadFormCov (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (B : EuclideanSpace ℝ (Fin K)) : Continuous (fun ϱ ↦ quadFormCov q ϱ B) := by
  simp_rw [quadFormCov_eq_sum_variance]
  exact continuous_sum_finset_moments Finset.univ fun i _ ↦
    (continuous_sum_finset_moments Finset.univ fun j _ ↦
      ((continuous_apply j).comp (continuous_apply i)).mul
        (continuous_const (X := ∀ i : Fin I, Fin (n i) → ℝ))).sub
      ((continuous_sum_finset_moments Finset.univ fun j _ ↦
        ((continuous_apply j).comp (continuous_apply i)).mul
          (continuous_const (X := ∀ i : Fin I, Fin (n i) → ℝ))).pow 2)

end NullMomentsAndConcavity

end

end Papers.arxiv_2606_04416
