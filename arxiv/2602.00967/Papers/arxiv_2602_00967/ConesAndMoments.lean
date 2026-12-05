module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Moments.MultivariateHaviland
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Euclidean Positivity Cones, $K$-Moments, and Euclidean Riesz–Haviland

This module formalizes the foundational definitions and preliminary results from Section 1 and
Subsection 2.1 of Philipp J. di Dio, *"Linear Operators
$T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver:
A Short Review"* (`arXiv:2602.00967v1`), over the canonical Euclidean space
`EuclideanSpace ℝ (Fin n)` for $\mathbb{R}^n$, proved under standard Lean axioms:

1. **Euclidean positivity cone $\mathrm{Pos}(K)$ and monomial evaluation**: `euclidPosCone`,
   closure invariance, antitonicity, cone operations, `euclidPosCone_eq_posCone_image`, and
   `euclidMonomialEval`.
2. **$K$-moment sequences, $K$-moment functionals, and Euclidean Riesz–Haviland**:
   `IsKMomentRepresentingMeasure`, `IsKMomentSequence`, `IsKMomentFunctionalMeasure`,
   `IsKMomentFunctional`, `rieszFunctionalEquiv`, `rieszFunctional`,
   `isKMomentFunctional_iff_nonneg_on_euclidPosCone`, and
   `isKMomentSequence_iff_rieszFunctional_nonneg`.

## Main declarations

* `Papers.arxiv_2602_00967.euclidPosCone`,
  `Papers.arxiv_2602_00967.euclidPosCone_eq_posCone_image`,
  `Papers.arxiv_2602_00967.euclidPosCone_closure`,
  `Papers.arxiv_2602_00967.convex_euclidPosCone`,
  `Papers.arxiv_2602_00967.continuous_eval_euclideanSpace`,
  `Papers.arxiv_2602_00967.euclidMonomialEval`,
  `Papers.arxiv_2602_00967.eval_monomial_eq_mul_euclidMonomialEval`,
  `Papers.arxiv_2602_00967.continuous_euclidMonomialEval`.
* `Papers.arxiv_2602_00967.IsKMomentRepresentingMeasure`,
  `Papers.arxiv_2602_00967.IsKMomentSequence`,
  `Papers.arxiv_2602_00967.IsKMomentFunctionalMeasure`,
  `Papers.arxiv_2602_00967.IsKMomentFunctional`,
  `Papers.arxiv_2602_00967.support_subset_iff_measure_compl_eq_zero`,
  `Papers.arxiv_2602_00967.rieszFunctionalEquiv`,
  `Papers.arxiv_2602_00967.rieszFunctional`,
  `Papers.arxiv_2602_00967.isKMomentRepresentingMeasure_iff_rieszFunctional`,
  `Papers.arxiv_2602_00967.isKMomentSequence_iff_isKMomentFunctional`,
  `Papers.arxiv_2602_00967.isKMomentFunctional_iff_nonneg_on_euclidPosCone`,
  `Papers.arxiv_2602_00967.isKMomentSequence_iff_rieszFunctional_nonneg`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`):

* Section 1, lines 190–194: `euclidPosCone` and cone properties.
* Section 2, Subsection 2.1, lines 214–233: `euclidMonomialEval`,
  `IsKMomentRepresentingMeasure`, `IsKMomentSequence`, `IsKMomentFunctionalMeasure`,
  `IsKMomentFunctional`, `rieszFunctional`, `isKMomentFunctional_iff_nonneg_on_euclidPosCone`,
  and `isKMomentSequence_iff_rieszFunctional_nonneg`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators

/-! ## Section 1: Euclidean Positivity Cone $\mathrm{Pos}(K)$ and Monomial Evaluation -/

section EuclidPosCone

variable {n : ℕ}

/-- The positivity cone $\mathrm{Pos}(K) = \{f \in \mathbb{R}[x_1, \dots, x_n] \mid
\forall x \in K,\, f(x) \ge 0\}$ of real polynomials nonnegative on
$K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$. -/
def euclidPosCone (K : Set (EuclideanSpace ℝ (Fin n))) : Set (MvPolynomial (Fin n) ℝ) :=
  {f | ∀ x ∈ K, 0 ≤ MvPolynomial.eval x f}

theorem euclidPosCone_def (K : Set (EuclideanSpace ℝ (Fin n))) :
    euclidPosCone K = {f | ∀ x ∈ K, 0 ≤ MvPolynomial.eval x f} := by rfl

@[simp, grind =]
theorem mem_euclidPosCone_iff {K : Set (EuclideanSpace ℝ (Fin n))} {f : MvPolynomial (Fin n) ℝ} :
    f ∈ euclidPosCone K ↔ ∀ x ∈ K, 0 ≤ MvPolynomial.eval x f := by rfl

@[simp]
theorem euclidPosCone_empty :
    euclidPosCone (∅ : Set (EuclideanSpace ℝ (Fin n))) = Set.univ := by
  ext f; simp

/-- `euclidPosCone` is antitone with respect to set inclusion. -/
theorem euclidPosCone_anti {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (h : K₁ ⊆ K₂) :
    euclidPosCone K₂ ⊆ euclidPosCone K₁ := by
  intro _ hf x hx; exact hf x (h hx)

/-- Bridge identifying `euclidPosCone K` with `MvPolynomial.posCone` of the image of $K$ under
`EuclideanSpace.equiv (Fin n) ℝ`. -/
theorem euclidPosCone_eq_posCone_image (K : Set (EuclideanSpace ℝ (Fin n))) :
    euclidPosCone K = MvPolynomial.posCone ((EuclideanSpace.equiv (Fin n) ℝ) '' K) := by
  ext f
  simp only [mem_euclidPosCone_iff, mem_posCone_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rfl

/-- Evaluation of a real multivariate polynomial on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_eval_euclideanSpace (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p :=
  p.continuous_eval.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- `euclidPosCone` is invariant under topological closure in Euclidean space. -/
@[simp]
theorem euclidPosCone_closure (K : Set (EuclideanSpace ℝ (Fin n))) :
    euclidPosCone (closure K) = euclidPosCone K := by
  ext f
  simp only [mem_euclidPosCone_iff]
  refine ⟨fun h x hx ↦ h x (subset_closure hx), fun h x hx ↦ ?_⟩
  exact closure_minimal (fun y hy ↦ h y hy)
    (isClosed_le continuous_const (continuous_eval_euclideanSpace f)) hx

/-- The zero polynomial belongs to `euclidPosCone K`. -/
theorem zero_mem_euclidPosCone (K : Set (EuclideanSpace ℝ (Fin n))) :
    (0 : MvPolynomial (Fin n) ℝ) ∈ euclidPosCone K := by simp

/-- The constant polynomial $1$ belongs to `euclidPosCone K`. -/
theorem one_mem_euclidPosCone (K : Set (EuclideanSpace ℝ (Fin n))) :
    (1 : MvPolynomial (Fin n) ℝ) ∈ euclidPosCone K := by simp

/-- `euclidPosCone K` is closed under addition. -/
theorem add_mem_euclidPosCone {K : Set (EuclideanSpace ℝ (Fin n))}
    {f g : MvPolynomial (Fin n) ℝ} (hf : f ∈ euclidPosCone K) (hg : g ∈ euclidPosCone K) :
    f + g ∈ euclidPosCone K := by
  intro x hx; rw [map_add]; exact add_nonneg (hf x hx) (hg x hx)

/-- `euclidPosCone K` is closed under finite sums. -/
theorem sum_mem_euclidPosCone {ι : Type*} {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : Finset ι} {g : ι → MvPolynomial (Fin n) ℝ}
    (hg : ∀ i ∈ s, g i ∈ euclidPosCone K) :
    (∑ i ∈ s, g i) ∈ euclidPosCone K := by
  rw [mem_euclidPosCone_iff]
  intro x hx
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi ↦ mem_euclidPosCone_iff.mp (hg i hi) x hx

/-- `euclidPosCone K` is closed under multiplication by nonnegative real scalars. -/
theorem smul_mem_euclidPosCone {K : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ} (hc : 0 ≤ c)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ euclidPosCone K) :
    c • f ∈ euclidPosCone K := by
  intro x hx
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; exact mul_nonneg hc (hf x hx)

/-- `euclidPosCone K` is closed under polynomial multiplication. -/
theorem mul_mem_euclidPosCone {K : Set (EuclideanSpace ℝ (Fin n))}
    {f g : MvPolynomial (Fin n) ℝ} (hf : f ∈ euclidPosCone K) (hg : g ∈ euclidPosCone K) :
    f * g ∈ euclidPosCone K := by
  intro x hx; rw [map_mul]; exact mul_nonneg (hf x hx) (hg x hx)

/-- Every squared polynomial lies in `euclidPosCone K`. -/
theorem sq_mem_euclidPosCone (K : Set (EuclideanSpace ℝ (Fin n))) (f : MvPolynomial (Fin n) ℝ) :
    f ^ 2 ∈ euclidPosCone K := by
  intro x _; rw [map_pow]; exact sq_nonneg _

/-- `euclidPosCone K` is a convex subset of `MvPolynomial (Fin n) ℝ`. -/
theorem convex_euclidPosCone (K : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (euclidPosCone K) :=
  fun _ hf _ hg _ _ ha hb _ ↦ add_mem_euclidPosCone (smul_mem_euclidPosCone ha hf)
    (smul_mem_euclidPosCone hb hg)

end EuclidPosCone

section MonomialEval

variable {n : ℕ}

/-- Multi-index monomial evaluation $x^\alpha = \prod_{i=1}^n x_i^{\alpha_i}$ on
`EuclideanSpace ℝ (Fin n)`. -/
def euclidMonomialEval (α : Fin n →₀ ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, x i ^ α i

theorem euclidMonomialEval_def (α : Fin n →₀ ℕ) :
    euclidMonomialEval α = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, x i ^ α i := by rfl

@[simp, grind =]
theorem euclidMonomialEval_apply (α : Fin n →₀ ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidMonomialEval α x = ∏ i : Fin n, x i ^ α i := by rfl

/-- Evaluating the zero multi-index monomial at any point yields `1`. -/
theorem euclidMonomialEval_zero (x : EuclideanSpace ℝ (Fin n)) :
    euclidMonomialEval (0 : Fin n →₀ ℕ) x = 1 := by simp

/-- Multi-index monomial evaluation converts multi-index addition into pointwise multiplication. -/
theorem euclidMonomialEval_add (α β : Fin n →₀ ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidMonomialEval (α + β) x = euclidMonomialEval α x * euclidMonomialEval β x := by
  simp only [euclidMonomialEval_apply, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Evaluating `MvPolynomial.monomial α c` at `x : EuclideanSpace ℝ (Fin n)` equals
`c * euclidMonomialEval α x`. -/
theorem eval_monomial_eq_mul_euclidMonomialEval (α : Fin n →₀ ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval x (MvPolynomial.monomial α c) = c * euclidMonomialEval α x := by
  rw [MvPolynomial.eval_monomial, euclidMonomialEval_apply]
  congr 1
  refine Finset.prod_subset (Finset.subset_univ α.support) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi]
  exact pow_zero _

/-- Multi-index monomial evaluation `euclidMonomialEval α` is continuous on Euclidean space. -/
@[fun_prop]
theorem continuous_euclidMonomialEval (α : Fin n →₀ ℕ) : Continuous (euclidMonomialEval α) := by
  rw [euclidMonomialEval_def]; fun_prop

end MonomialEval

/-! ## Section 2.1: $K$-Moment Sequences, $K$-Moment Functionals, and Euclidean Riesz–Haviland -/

section MomentDefs

variable {n : ℕ}

/-- A Borel measure $\mu$ on `EuclideanSpace ℝ (Fin n)` is a $K$-moment representing measure for a
sequence $s : (\mathrm{Fin}\;n \to_0 \mathbb{N}) \to \mathbb{R}$ if $\mathrm{supp}\,\mu \subseteq K$
and every monomial $x^\alpha$ is $\mu$-integrable on $K$ with $s_\alpha = \int_K x^\alpha\,d\mu$. -/
def IsKMomentRepresentingMeasure (K : Set (EuclideanSpace ℝ (Fin n)))
    (s : (Fin n →₀ ℕ) → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Measure.support μ ⊆ K ∧
    ∀ α : Fin n →₀ ℕ,
      IntegrableOn (euclidMonomialEval α) K μ ∧ s α = ∫ x in K, euclidMonomialEval α x ∂μ

theorem isKMomentRepresentingMeasure_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (s : (Fin n →₀ ℕ) → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsKMomentRepresentingMeasure K s μ ↔
      Measure.support μ ⊆ K ∧ ∀ α : Fin n →₀ ℕ,
        IntegrableOn (euclidMonomialEval α) K μ ∧
          s α = ∫ x in K, euclidMonomialEval α x ∂μ := by rfl

@[simp, grind =]
theorem isKMomentRepresentingMeasure_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsKMomentRepresentingMeasure K s μ ↔
      Measure.support μ ⊆ K ∧ ∀ α : Fin n →₀ ℕ,
        IntegrableOn (euclidMonomialEval α) K μ ∧
          s α = ∫ x in K, euclidMonomialEval α x ∂μ := by rfl

/-- A sequence $s : (\mathrm{Fin}\;n \to_0 \mathbb{N}) \to \mathbb{R}$ is a $K$-moment sequence if
it admits a $K$-moment representing Borel measure on `EuclideanSpace ℝ (Fin n)`. -/
def IsKMomentSequence (K : Set (EuclideanSpace ℝ (Fin n))) (s : (Fin n →₀ ℕ) → ℝ) : Prop :=
  ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsKMomentRepresentingMeasure K s μ

theorem isKMomentSequence_def (K : Set (EuclideanSpace ℝ (Fin n))) (s : (Fin n →₀ ℕ) → ℝ) :
    IsKMomentSequence K s ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsKMomentRepresentingMeasure K s μ := by rfl

@[simp, grind =]
theorem isKMomentSequence_iff {K : Set (EuclideanSpace ℝ (Fin n))} {s : (Fin n →₀ ℕ) → ℝ} :
    IsKMomentSequence K s ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsKMomentRepresentingMeasure K s μ := by rfl

/-- A Borel measure $\mu$ on `EuclideanSpace ℝ (Fin n)` represents a linear functional
$L : \mathbb{R}[x_1, \dots, x_n] \to_{\mathbb{R}} \mathbb{R}$ on $K$ when
$\mathrm{supp}\,\mu \subseteq K$ and every polynomial $p$ is $\mu$-integrable on $K$ with
$L(p) = \int_K p(x)\,d\mu(x)$. -/
def IsKMomentFunctionalMeasure (K : Set (EuclideanSpace ℝ (Fin n)))
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Measure.support μ ⊆ K ∧
    ∀ p : MvPolynomial (Fin n) ℝ,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) K μ ∧
        L p = ∫ x in K, MvPolynomial.eval x p ∂μ

theorem isKMomentFunctionalMeasure_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsKMomentFunctionalMeasure K L μ ↔
      Measure.support μ ⊆ K ∧ ∀ p : MvPolynomial (Fin n) ℝ,
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) K μ ∧
          L p = ∫ x in K, MvPolynomial.eval x p ∂μ := by rfl

@[simp, grind =]
theorem isKMomentFunctionalMeasure_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsKMomentFunctionalMeasure K L μ ↔
      Measure.support μ ⊆ K ∧ ∀ p : MvPolynomial (Fin n) ℝ,
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) K μ ∧
          L p = ∫ x in K, MvPolynomial.eval x p ∂μ := by rfl

/-- A linear functional $L : \mathbb{R}[x_1, \dots, x_n] \to_{\mathbb{R}} \mathbb{R}$ is a
$K$-moment functional if it admits a representing Borel measure supported in $K$. -/
def IsKMomentFunctional (K : Set (EuclideanSpace ℝ (Fin n)))
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsKMomentFunctionalMeasure K L μ

theorem isKMomentFunctional_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsKMomentFunctional K L ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsKMomentFunctionalMeasure K L μ := by rfl

@[simp, grind =]
theorem isKMomentFunctional_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} :
    IsKMomentFunctional K L ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsKMomentFunctionalMeasure K L μ := by rfl

end MomentDefs

section SupportAndIntegralAPI

variable {n : ℕ}

private lemma measure_compl_eq_zero_of_support_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hsupp : Measure.support μ ⊆ K) : μ Kᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hsupp) μ.measure_compl_support

private lemma restrict_eq_self_of_support_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hsupp : Measure.support μ ⊆ K) : μ.restrict K = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (measure_compl_eq_zero_of_support_subset hsupp))

/-- For a closed subset $K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$,
$\mathrm{supp}\,\mu \subseteq K$ holds if and only if $\mu(K^c) = 0$. -/
theorem support_subset_iff_measure_compl_eq_zero {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure.support μ ⊆ K ↔ μ Kᶜ = 0 := by
  exact ⟨measure_compl_eq_zero_of_support_subset,
    fun hKc ↦ Measure.support_subset_of_isClosed hK (ae_iff.mpr hKc)⟩

/-- The topological support of a $K$-moment representing measure is contained in $K$. -/
theorem IsKMomentRepresentingMeasure.support_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) : Measure.support μ ⊆ K := by exact hμ.1

/-- Every monomial $x^\alpha$ is integrable on $K$ under a $K$-moment representing measure. -/
theorem IsKMomentRepresentingMeasure.integrableOn {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) (α : Fin n →₀ ℕ) :
    IntegrableOn (euclidMonomialEval α) K μ := by exact (hμ.2 α).1

/-- Under a $K$-moment representing measure, $s_\alpha = \int_K x^\alpha\,d\mu(x)$. -/
theorem IsKMomentRepresentingMeasure.eq_setIntegral {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) (α : Fin n →₀ ℕ) :
    s α = ∫ x in K, euclidMonomialEval α x ∂μ := by exact (hμ.2 α).2

/-- Any $K$-moment representing measure assigns measure zero to $K^c$. -/
theorem IsKMomentRepresentingMeasure.measure_compl_eq_zero {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) : μ Kᶜ = 0 := by
  exact measure_compl_eq_zero_of_support_subset hμ.1

/-- Every monomial $x^\alpha$ is integrable over the entire Euclidean space under a $K$-moment
representing measure. -/
theorem IsKMomentRepresentingMeasure.integrable {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) (α : Fin n →₀ ℕ) :
    Integrable (euclidMonomialEval α) μ := by
  have h := (hμ.2 α).1
  rwa [IntegrableOn, restrict_eq_self_of_support_subset hμ.1] at h

/-- Every $K$-moment representing measure on `EuclideanSpace ℝ (Fin n)` is a finite measure. -/
theorem IsKMomentRepresentingMeasure.isFiniteMeasure {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) : IsFiniteMeasure μ := by
  have hint : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) μ := by
    simpa [euclidMonomialEval_def] using hμ.integrable 0
  exact (integrable_const_iff.mp hint).resolve_left one_ne_zero

/-- Under a $K$-moment representing measure, $s_\alpha = \int x^\alpha\,d\mu(x)$. -/
theorem IsKMomentRepresentingMeasure.eq_integral {K : Set (EuclideanSpace ℝ (Fin n))}
    {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure K s μ) (α : Fin n →₀ ℕ) :
    s α = ∫ x, euclidMonomialEval α x ∂μ := by
  rw [(hμ.2 α).2, restrict_eq_self_of_support_subset hμ.1]

/-- The topological support of a representing measure for a $K$-moment functional is contained in
$K$. -/
theorem IsKMomentFunctionalMeasure.support_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) : Measure.support μ ⊆ K := by exact hμ.1

/-- Every polynomial is integrable on $K$ under a $K$-moment functional representing measure. -/
theorem IsKMomentFunctionalMeasure.integrableOn {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) (p : MvPolynomial (Fin n) ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) K μ := by
  exact (hμ.2 p).1

/-- Under a $K$-moment functional representing measure, $L(p) = \int_K p(x)\,d\mu(x)$. -/
theorem IsKMomentFunctionalMeasure.eq_setIntegral {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) (p : MvPolynomial (Fin n) ℝ) :
    L p = ∫ x in K, MvPolynomial.eval x p ∂μ := by exact (hμ.2 p).2

/-- Any representing measure for a $K$-moment functional assigns measure zero to $K^c$. -/
theorem IsKMomentFunctionalMeasure.measure_compl_eq_zero {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) : μ Kᶜ = 0 := by
  exact measure_compl_eq_zero_of_support_subset hμ.1

/-- Every polynomial is integrable over the entire Euclidean space under a $K$-moment functional
representing measure. -/
theorem IsKMomentFunctionalMeasure.integrable {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) μ := by
  have h := (hμ.2 p).1
  rwa [IntegrableOn, restrict_eq_self_of_support_subset hμ.1] at h

/-- Every representing measure for a $K$-moment functional on `EuclideanSpace ℝ (Fin n)` is a
finite measure. -/
theorem IsKMomentFunctionalMeasure.isFiniteMeasure {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) : IsFiniteMeasure μ := by
  have hint : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) μ := by
    simpa using hμ.integrable 1
  exact (integrable_const_iff.mp hint).resolve_left one_ne_zero

/-- Under a $K$-moment functional representing measure, $L(p) = \int p(x)\,d\mu(x)$. -/
theorem IsKMomentFunctionalMeasure.eq_integral {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) (p : MvPolynomial (Fin n) ℝ) :
    L p = ∫ x, MvPolynomial.eval x p ∂μ := by
  rw [(hμ.2 p).2, restrict_eq_self_of_support_subset hμ.1]

/-- Any functional represented by a $K$-moment functional measure is nonnegative on
`euclidPosCone K`. -/
theorem IsKMomentFunctionalMeasure.nonneg_of_mem_euclidPosCone {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentFunctionalMeasure K L μ) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ euclidPosCone K) : 0 ≤ L p := by
  rw [hμ.eq_integral p]
  refine integral_nonneg_of_ae (ae_iff.mpr ?_)
  exact measure_mono_null (t := Kᶜ) (fun x hx hxK ↦ hx (hp x hxK)) hμ.measure_compl_eq_zero

/-- Every $K$-moment functional is nonnegative on `euclidPosCone K`. -/
theorem IsKMomentFunctional.nonneg_of_mem_euclidPosCone {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hL : IsKMomentFunctional K L)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ euclidPosCone K) : 0 ≤ L p := by
  rcases hL with ⟨_, hμ⟩; exact hμ.nonneg_of_mem_euclidPosCone hp

end SupportAndIntegralAPI

section RieszFunctionalAndHaviland

variable {n : ℕ}

/-- Canonical $\mathbb{R}$-linear equivalence between real multi-index sequences and linear
functionals $L : \mathbb{R}[x_1, \dots, x_n] \to_{\mathbb{R}} \mathbb{R}$. -/
def rieszFunctionalEquiv :
    ((Fin n →₀ ℕ) → ℝ) ≃ₗ[ℝ] (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :=
  (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ

theorem rieszFunctionalEquiv_def :
    rieszFunctionalEquiv (n := n) = (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ := by rfl

/-- The Riesz linear functional $L_s : \mathbb{R}[x_1, \dots, x_n] \to_{\mathbb{R}} \mathbb{R}$
associated with a multi-index sequence $s$, characterized by $L_s(c x^\alpha) = c s_\alpha$. -/
def rieszFunctional (s : (Fin n →₀ ℕ) → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  rieszFunctionalEquiv s

theorem rieszFunctional_def (s : (Fin n →₀ ℕ) → ℝ) :
    rieszFunctional s = rieszFunctionalEquiv s := by rfl

@[simp, grind =]
theorem rieszFunctional_monomial (s : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) (c : ℝ) :
    rieszFunctional s (MvPolynomial.monomial α c) = c * s α := by
  rw [rieszFunctional, rieszFunctionalEquiv,
    show MvPolynomial.monomial α c = c • MvPolynomial.basisMonomials (Fin n) ℝ α by
      rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    map_smul, (MvPolynomial.basisMonomials (Fin n) ℝ).constr_basis ℝ s α, smul_eq_mul]

/-- Explicit expansion of `rieszFunctional s p` over `p.support`. -/
theorem rieszFunctional_apply (s : (Fin n →₀ ℕ) → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    rieszFunctional s p = ∑ α ∈ p.support, p.coeff α * s α := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  simp only [map_sum, rieszFunctional_monomial]

@[simp, grind =]
theorem rieszFunctionalEquiv_symm_apply (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (α : Fin n →₀ ℕ) :
    rieszFunctionalEquiv.symm L α = L (MvPolynomial.monomial α 1) := by rfl

@[simp]
theorem rieszFunctional_symm (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    rieszFunctional (rieszFunctionalEquiv.symm L) = L := by
  exact rieszFunctionalEquiv.apply_symm_apply L

/-- A Borel measure $\mu$ represents a sequence $s$ on $K$ if and only if $\mu$ represents its
Riesz functional `rieszFunctional s` on $K$. -/
theorem isKMomentRepresentingMeasure_iff_rieszFunctional
    (K : Set (EuclideanSpace ℝ (Fin n))) (s : (Fin n →₀ ℕ) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsKMomentRepresentingMeasure K s μ ↔
      IsKMomentFunctionalMeasure K (rieszFunctional s) μ := by
  refine ⟨fun ⟨hsupp, hrep⟩ ↦ ⟨hsupp, fun p ↦ ?_⟩, fun ⟨hsupp, hrep⟩ ↦ ⟨hsupp, fun α ↦ ?_⟩⟩
  · have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) =
        fun x ↦ ∑ α ∈ p.support, p.coeff α * euclidMonomialEval α x := by
      ext x
      conv_lhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum, eval_monomial_eq_mul_euclidMonomialEval]
    rw [hfun]
    refine ⟨integrable_finsetSum p.support fun α _ ↦ ((hrep α).1).const_mul _, ?_⟩
    rw [rieszFunctional_apply, integral_finsetSum p.support fun α _ ↦ ((hrep α).1).const_mul _]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, ← (hrep α).2]
  · have h := hrep (MvPolynomial.monomial α 1)
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval x (MvPolynomial.monomial α (1 : ℝ))) = euclidMonomialEval α := by
      ext x; simp [eval_monomial_eq_mul_euclidMonomialEval]
    rwa [hfun, rieszFunctional_monomial, one_mul] at h

/-- A sequence $s$ is a $K$-moment sequence if and only if `rieszFunctional s` is a $K$-moment
functional. -/
theorem isKMomentSequence_iff_isKMomentFunctional (K : Set (EuclideanSpace ℝ (Fin n)))
    (s : (Fin n →₀ ℕ) → ℝ) :
    IsKMomentSequence K s ↔ IsKMomentFunctional K (rieszFunctional s) := by
  exact exists_congr fun μ ↦ isKMomentRepresentingMeasure_iff_rieszFunctional K s μ

/-- **Euclidean Riesz–Haviland Theorem** (functional form): for any closed subset
$K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$, a linear functional
$L : \mathbb{R}[x_1, \dots, x_n] \to_{\mathbb{R}} \mathbb{R}$ is a $K$-moment functional if and
only if $L(p) \ge 0$ for every $p \in \mathrm{Pos}(K)$. -/
theorem isKMomentFunctional_iff_nonneg_on_euclidPosCone {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsKMomentFunctional K L ↔ ∀ p ∈ euclidPosCone K, 0 ≤ L p := by
  refine ⟨fun hL _ hp ↦ hL.nonneg_of_mem_euclidPosCone hp, fun hL ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have heK : IsClosed (e '' K) := e.isClosed_image.mpr hK
  have hL' : ∀ p ∈ MvPolynomial.posCone (e '' K), 0 ≤ L p := by
    rwa [euclidPosCone_eq_posCone_image] at hL
  obtain ⟨ν, _, _, _, hν_compl, hν_rep⟩ := (exists_isMvMomentMeasure_iff heK L).mpr hL'
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := ν.map e.symm
  have hμ_Kc : μ Kᶜ = 0 := by
    rw [Measure.map_apply e.symm.measurable hK.isOpen_compl.measurableSet]
    have hpre : e.symm ⁻¹' Kᶜ = (e '' K)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
      exact ⟨fun hy x hx hxy ↦ hy (hxy ▸ e.symm_apply_apply x ▸ hx),
        fun hy hyK ↦ hy (e.symm y) hyK (e.apply_symm_apply y)⟩
    rwa [hpre]
  have hsupp : Measure.support μ ⊆ K :=
    (support_subset_iff_measure_compl_eq_zero hK μ).mpr hμ_Kc
  refine ⟨μ, hsupp, fun p ↦ ?_⟩
  rw [IntegrableOn, restrict_eq_self_of_support_subset hsupp]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) ∘ e.symm =
      fun y : Fin n → ℝ ↦ MvPolynomial.eval y p := by
    ext y; change MvPolynomial.eval (e (e.symm y)) p = MvPolynomial.eval y p
    rw [e.apply_symm_apply]
  refine ⟨(e.symm.measurableEmbedding.integrable_map_iff).mpr (by rw [hcomp]; exact (hν_rep p).1),
    ?_⟩
  rw [integral_map e.symm.continuous.aemeasurable
    (continuous_eval_euclideanSpace p).aestronglyMeasurable]
  exact (hν_rep p).2.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (congrFun hcomp y).symm))

/-- **Euclidean Riesz–Haviland Theorem** (sequence form): for any closed subset
$K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$, a multi-index sequence $s$ is
a $K$-moment sequence if and only if $L_s(p) \ge 0$ for all $p \in \mathrm{Pos}(K)$. -/
theorem isKMomentSequence_iff_rieszFunctional_nonneg {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (s : (Fin n →₀ ℕ) → ℝ) :
    IsKMomentSequence K s ↔ ∀ p ∈ euclidPosCone K, 0 ≤ rieszFunctional s p :=
  (isKMomentSequence_iff_isKMomentFunctional K s).trans
    (isKMomentFunctional_iff_nonneg_on_euclidPosCone hK (rieszFunctional s))

/-- **Non-degenerate $K$-moment sequence and functional witness**: for $n = 1$ on the proper
closed half-line $K = \{x : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;1) \mid
0 \le x\;0\}$ with Dirac measure $\mu = \delta_{e_0}$ at $e_0 = (1)$, constant moment
sequence $s_\alpha = 1$, and nonzero polynomial $p = x_0^2 + 1$, all joint hypotheses and
conclusions of the $K$-moment sequence, $K$-moment functional, and Riesz–Haviland
characterizations hold simultaneously with $L_s(p) > 0$. -/
theorem exists_nondegenerate_isKMomentSequence_and_functional :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))) (s : (Fin 1 →₀ ℕ) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (p : MvPolynomial (Fin 1) ℝ),
      IsClosed K ∧ K.Nonempty ∧ K ≠ Set.univ ∧
        IsKMomentRepresentingMeasure K s μ ∧ IsKMomentSequence K s ∧
        IsKMomentFunctionalMeasure K (rieszFunctional s) μ ∧
        IsKMomentFunctional K (rieszFunctional s) ∧
        p ∈ euclidPosCone K ∧ p ≠ 0 ∧ 0 < rieszFunctional s p := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₀
  let s : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ 1
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2 + 1
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hx₀_eq : x₀ 0 = 1 := by simp [x₀]
  have hx₀_mem : x₀ ∈ K := by simp [K, hx₀_eq]
  have hK_nonempty : K.Nonempty := ⟨x₀, hx₀_mem⟩
  have hK_ne_univ : K ≠ Set.univ := by
    intro hKu
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
    have hy₀ : y₀ ∈ K := hKu ▸ Set.mem_univ y₀
    have hy₀_eq : y₀ 0 = -1 := by simp [y₀]
    have hle : (0 : ℝ) ≤ -1 := by simpa [K, hy₀_eq] using hy₀
    linarith
  have hsupp : Measure.support μ ⊆ K := by
    rw [support_subset_iff_measure_compl_eq_zero hK_closed μ]
    simp [μ, hx₀_mem]
  have hrestrict : μ.restrict K = μ := restrict_eq_self_of_support_subset hsupp
  have hrep : IsKMomentRepresentingMeasure K s μ := by
    refine ⟨hsupp, fun α ↦ ?_⟩
    rw [IntegrableOn, hrestrict]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, euclidMonomialEval_apply, Fin.prod_univ_one, hx₀_eq, one_pow]
  have hseq : IsKMomentSequence K s := ⟨μ, hrep⟩
  have hfunc_rep : IsKMomentFunctionalMeasure K (rieszFunctional s) μ :=
    (isKMomentRepresentingMeasure_iff_rieszFunctional K s μ).mp hrep
  have hfunc : IsKMomentFunctional K (rieszFunctional s) := ⟨μ, hfunc_rep⟩
  have hp_mem : p ∈ euclidPosCone K := by
    rw [mem_euclidPosCone_iff]
    intro x _
    simp only [p, map_add, map_pow, MvPolynomial.eval_X, map_one]
    positivity
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) hp0
    simp [p] at hev
  have hp_pos : 0 < rieszFunctional s p := by
    rw [hfunc_rep.eq_integral p, integral_dirac]
    simp only [p, map_add, map_pow, MvPolynomial.eval_X, hx₀_eq, one_pow, map_one]
    linarith
  exact ⟨K, s, μ, p, hK_closed, hK_nonempty, hK_ne_univ, hrep, hseq, hfunc_rep, hfunc,
    hp_mem, hp_ne, hp_pos⟩

end RieszFunctionalAndHaviland

end Papers.arxiv_2602_00967

end
