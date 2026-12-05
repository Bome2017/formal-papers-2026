module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2602_00967.ConesAndMoments
public import Papers.arxiv_2602_00967.OperatorRepresentations

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# $K$-Positivity Preservers on $\mathbb{R}[x_1, \dots, x_n]$

This module formalizes Section 4 of Philipp J. di Dio, *"Linear Operators
$T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver:
A Short Review"* (`arXiv:2602.00967v1`), over `EuclideanSpace ℝ (Fin n)` and
`MvPolynomial (Fin n) ℝ`, proved under standard Lean axioms:

1. **$K$-positivity preservers and $\mathbb{R}^n$-positivity preservers**:
   `IsKPositivityPreserver`, `IsPositivityPreserver`, cone and composition closure properties,
   closure invariance, and the empty-set property `isKPositivityPreserver_empty`.
2. **Finite-rank moment operators and infinite-rank non-representability**:
   `finiteMomentRankOp`, `isKPositivityPreserver_finiteMomentRankOp`, finite-dimensionality of
   `LinearMap.range (finiteMomentRankOp l p)`, infinite-dimensionality of
   `MvPolynomial (Fin n) ℝ` for $n > 0$, and non-representability of the identity operator
   `not_exists_finiteMomentRankOp_eq_id`.
3. **Frozen-point constant-coefficient differential operators $T_y$**:
   `frozenDiffOp` and the diagonal evaluation identity `eval_frozenDiffOp_self` showing
   $(T_y f)(y) = (T f)(y)$.
4. **Moment-sequence characterization of $K$-positivity preservers and Borcea's theorem**:
   `isKPositivityPreserver_diffSeriesOp_iff`, `isKPositivityPreserver_iff_isKMomentSequence`,
   `eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure`,
   `isPositivityPreserver_diffSeriesOp_iff`, `isPositivityPreserver_iff_isKMomentSequence`, and
   `eval_frozenDiffOp_eq_integral_univ`.

## Main declarations

* `Papers.arxiv_2602_00967.IsKPositivityPreserver`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_iff`,
  `Papers.arxiv_2602_00967.IsPositivityPreserver`,
  `Papers.arxiv_2602_00967.isPositivityPreserver_iff`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_closure`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_empty`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_zero`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_id`,
  `Papers.arxiv_2602_00967.IsKPositivityPreserver.add`,
  `Papers.arxiv_2602_00967.IsKPositivityPreserver.smul`,
  `Papers.arxiv_2602_00967.IsKPositivityPreserver.comp`,
  `Papers.arxiv_2602_00967.IsKPositivityPreserver.pow`.
* `Papers.arxiv_2602_00967.finiteMomentRankOp`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_finiteMomentRankOp`,
  `Papers.arxiv_2602_00967.isPositivityPreserver_finiteMomentRankOp`,
  `Papers.arxiv_2602_00967.range_finiteMomentRankOp_le_span`,
  `Papers.arxiv_2602_00967.finite_range_finiteMomentRankOp`,
  `Papers.arxiv_2602_00967.not_exists_finiteMomentRankOp_of_not_finite_range`,
  `Papers.arxiv_2602_00967.not_finite_mvPolynomial_of_pos`,
  `Papers.arxiv_2602_00967.not_exists_finiteMomentRankOp_eq_id`,
  `Papers.arxiv_2602_00967.ne_finiteMomentRankOp_id`,
  `Papers.arxiv_2602_00967.exists_finiteMomentRankOp_eq_id_zero`,
  `Papers.arxiv_2602_00967.exists_nondegenerate_finiteMomentRankOp`.
* `Papers.arxiv_2602_00967.frozenDiffOp`,
  `Papers.arxiv_2602_00967.frozenDiffOp_C`,
  `Papers.arxiv_2602_00967.eval_frozenDiffOp_eq_sum`,
  `Papers.arxiv_2602_00967.eval_diffSeriesOp_eq_sum`,
  `Papers.arxiv_2602_00967.eval_frozenDiffOp_self`.
* `Papers.arxiv_2602_00967.mem_sub_singleton_iff`,
  `Papers.arxiv_2602_00967.isClosed_sub_singleton`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_diffSeriesOp_iff`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_iff_isKMomentSequence`,
  `Papers.arxiv_2602_00967.isKPositivityPreserver_iff_canonicalCoeff_isKMomentSequence`,
  `Papers.arxiv_2602_00967.eval_frozenDiffOp_eq_integral`,
  `Papers.arxiv_2602_00967.eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure`,
  `Papers.arxiv_2602_00967.eval_diffSeriesOp_eq_integral_of_isKMomentRepresentingMeasure`.
* `Papers.arxiv_2602_00967.isPositivityPreserver_diffSeriesOp_iff`,
  `Papers.arxiv_2602_00967.isPositivityPreserver_iff_isKMomentSequence`,
  `Papers.arxiv_2602_00967.isPositivityPreserver_iff_canonicalCoeff_isKMomentSequence`,
  `Papers.arxiv_2602_00967.isPositivityPreserver_diffSeriesOp_C_iff`,
  `Papers.arxiv_2602_00967.integrable_eval_add_univ`,
  `Papers.arxiv_2602_00967.eval_frozenDiffOp_eq_integral_univ`,
  `Papers.arxiv_2602_00967.not_isPositivityPreserver_pderiv`,
  `Papers.arxiv_2602_00967.exists_nondegenerate_frozenDiffOp_integral`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 4 (, lines 445–598):

* Definition 4.1 (lines 453–465): `IsKPositivityPreserver`, `IsPositivityPreserver`, and
  cone/algebraic closure lemmas.
* Empty-set remarks (lines 468–477 and 571): `isKPositivityPreserver_empty`.
* Example 4.2 (, lines 480–492): `finiteMomentRankOp`,
  `isKPositivityPreserver_finiteMomentRankOp`, `isPositivityPreserver_finiteMomentRankOp`.
* Example 4.3 (, lines 498–518) and finite-rank remark
  (lines 521–522): `isKPositivityPreserver_id`, `range_finiteMomentRankOp_le_span`,
  `finite_range_finiteMomentRankOp`, `not_exists_finiteMomentRankOp_of_not_finite_range`,
  `not_finite_mvPolynomial_of_pos`, `not_exists_finiteMomentRankOp_eq_id`.
* Definition 4.4 (, Eq. , lines 528–543): `frozenDiffOp`,
  `eval_frozenDiffOp_self`.
* Theorem 4.5 (, lines 549–568): `mem_sub_singleton_iff`,
  `isClosed_sub_singleton`, `isKPositivityPreserver_diffSeriesOp_iff`,
  `isKPositivityPreserver_iff_isKMomentSequence`,
  `isKPositivityPreserver_iff_canonicalCoeff_isKMomentSequence`,
  `eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure`,
  `eval_diffSeriesOp_eq_integral_of_isKMomentRepresentingMeasure`.
* Corollary 4.6 (, lines 577–596):
  `isPositivityPreserver_diffSeriesOp_iff`, `isPositivityPreserver_iff_isKMomentSequence`,
  `isPositivityPreserver_iff_canonicalCoeff_isKMomentSequence`,
  `isPositivityPreserver_diffSeriesOp_C_iff`, `integrable_eval_add_univ`,
  `eval_frozenDiffOp_eq_integral_univ`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory MeasureTheory Set
open scoped BigOperators Pointwise

/-! ### $K$-Positivity Preservers and Closure Properties -/

section DefsAndClosure

variable {n : ℕ}

/-- A linear operator $T : \mathbb{R}[x_1, \dots, x_n] \to \mathbb{R}[x_1, \dots, x_n]$ is a
$K$-positivity preserver for $K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$
if $T(\mathrm{Pos}(K)) \subseteq \mathrm{Pos}(K)$. -/
def IsKPositivityPreserver (K : Set (EuclideanSpace ℝ (Fin n)))
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) : Prop :=
  T '' euclidPosCone K ⊆ euclidPosCone K

theorem isKPositivityPreserver_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver K T ↔ T '' euclidPosCone K ⊆ euclidPosCone K := by rfl

@[simp, grind =]
theorem isKPositivityPreserver_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsKPositivityPreserver K T ↔ ∀ p ∈ euclidPosCone K, T p ∈ euclidPosCone K := by
  exact Set.image_subset_iff

/-- Applying a $K$-positivity preserver to a polynomial in `euclidPosCone K` yields a polynomial
in `euclidPosCone K`. -/
theorem IsKPositivityPreserver.apply_mem {K : Set (EuclideanSpace ℝ (Fin n))}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K T) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ euclidPosCone K) : T p ∈ euclidPosCone K := by
  exact isKPositivityPreserver_iff.mp hT p hp

/-- Any $K$-positivity preserver maps `euclidPosCone K` into itself as a `Set.MapsTo` predicate. -/
theorem IsKPositivityPreserver.mapsTo {K : Set (EuclideanSpace ℝ (Fin n))}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K T) :
    Set.MapsTo T (euclidPosCone K) (euclidPosCone K) := by
  exact isKPositivityPreserver_iff.mp hT

/-- A linear operator $T : \mathbb{R}[x_1, \dots, x_n] \to \mathbb{R}[x_1, \dots, x_n]$ is a
positivity preserver if it preserves polynomials nonnegative on all of
`EuclideanSpace ℝ (Fin n)`. -/
def IsPositivityPreserver
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) : Prop :=
  IsKPositivityPreserver Set.univ T

theorem isPositivityPreserver_def
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsPositivityPreserver T ↔ IsKPositivityPreserver Set.univ T := by rfl

@[simp, grind =]
theorem isPositivityPreserver_iff
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsPositivityPreserver T ↔
      ∀ p ∈ euclidPosCone Set.univ, T p ∈ euclidPosCone Set.univ := by
  exact isKPositivityPreserver_iff

/-- Applying a positivity preserver to a globally nonnegative polynomial yields a globally
nonnegative polynomial. -/
theorem IsPositivityPreserver.apply_mem
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsPositivityPreserver T) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ euclidPosCone Set.univ) : T p ∈ euclidPosCone Set.univ := by
  exact isPositivityPreserver_iff.mp hT p hp

/-- `IsKPositivityPreserver` is invariant under taking the topological closure of $K$. -/
theorem isKPositivityPreserver_closure (K : Set (EuclideanSpace ℝ (Fin n)))
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver (closure K) T ↔ IsKPositivityPreserver K T := by
  simp only [isKPositivityPreserver_iff, euclidPosCone_closure]

/-- Every linear operator on `MvPolynomial (Fin n) ℝ` is an $\emptyset$-positivity preserver, since
$\mathrm{Pos}(\emptyset) = \mathbb{R}[x_1, \dots, x_n]$. -/
theorem isKPositivityPreserver_empty
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver (∅ : Set (EuclideanSpace ℝ (Fin n))) T := by
  simp

/-- The zero linear operator is a $K$-positivity preserver for every subset $K$. -/
theorem isKPositivityPreserver_zero (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsKPositivityPreserver K 0 :=
  isKPositivityPreserver_iff.mpr fun _ _ ↦ zero_mem_euclidPosCone K

/-- The zero linear operator is a positivity preserver. -/
theorem isPositivityPreserver_zero :
    IsPositivityPreserver (0 : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) := by
  exact isKPositivityPreserver_zero Set.univ

/-- The identity linear operator is a $K$-positivity preserver for every subset $K$. -/
theorem isKPositivityPreserver_id (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsKPositivityPreserver K LinearMap.id :=
  isKPositivityPreserver_iff.mpr fun _ hp ↦ hp

/-- The identity linear operator is a positivity preserver. -/
theorem isPositivityPreserver_id :
    IsPositivityPreserver (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) := by
  exact isKPositivityPreserver_id Set.univ

/-- The cone of $K$-positivity preservers is closed under addition. -/
theorem IsKPositivityPreserver.add {K : Set (EuclideanSpace ℝ (Fin n))}
    {T₁ T₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT₁ : IsKPositivityPreserver K T₁) (hT₂ : IsKPositivityPreserver K T₂) :
    IsKPositivityPreserver K (T₁ + T₂) :=
  isKPositivityPreserver_iff.mpr fun _ hp ↦
    add_mem_euclidPosCone (hT₁.apply_mem hp) (hT₂.apply_mem hp)

/-- The cone of positivity preservers is closed under addition. -/
theorem IsPositivityPreserver.add
    {T₁ T₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT₁ : IsPositivityPreserver T₁) (hT₂ : IsPositivityPreserver T₂) :
    IsPositivityPreserver (T₁ + T₂) := by
  exact IsKPositivityPreserver.add hT₁ hT₂

/-- The cone of $K$-positivity preservers is closed under nonnegative real scalar
multiplication. -/
theorem IsKPositivityPreserver.smul {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : ℝ} (hc : 0 ≤ c)
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K T) :
    IsKPositivityPreserver K (c • T) :=
  isKPositivityPreserver_iff.mpr fun _ hp ↦ smul_mem_euclidPosCone hc (hT.apply_mem hp)

/-- The cone of positivity preservers is closed under nonnegative real scalar multiplication. -/
theorem IsPositivityPreserver.smul {c : ℝ} (hc : 0 ≤ c)
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsPositivityPreserver T) :
    IsPositivityPreserver (c • T) := by
  exact IsKPositivityPreserver.smul hc hT

/-- $K$-positivity preservers are closed under operator composition. -/
theorem IsKPositivityPreserver.comp {K : Set (EuclideanSpace ℝ (Fin n))}
    {T₁ T₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT₁ : IsKPositivityPreserver K T₁) (hT₂ : IsKPositivityPreserver K T₂) :
    IsKPositivityPreserver K (T₁.comp T₂) :=
  isKPositivityPreserver_iff.mpr fun _ hp ↦ hT₁.apply_mem (hT₂.apply_mem hp)

/-- Positivity preservers are closed under operator composition. -/
theorem IsPositivityPreserver.comp
    {T₁ T₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT₁ : IsPositivityPreserver T₁) (hT₂ : IsPositivityPreserver T₂) :
    IsPositivityPreserver (T₁.comp T₂) := by
  exact IsKPositivityPreserver.comp hT₁ hT₂

/-- $K$-positivity preservers are closed under arbitrary natural-number operator powers. -/
theorem IsKPositivityPreserver.pow {K : Set (EuclideanSpace ℝ (Fin n))}
    {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hT : IsKPositivityPreserver K T) (m : ℕ) :
    IsKPositivityPreserver K (T ^ m) := by
  induction m with
  | zero => rw [pow_zero, Module.End.one_eq_id]; exact isKPositivityPreserver_id K
  | succ m ih => rw [pow_succ', Module.End.mul_eq_comp]; exact hT.comp ih

/-- Positivity preservers are closed under arbitrary natural-number operator powers. -/
theorem IsPositivityPreserver.pow
    {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hT : IsPositivityPreserver T) (m : ℕ) :
    IsPositivityPreserver (T ^ m) := by
  exact IsKPositivityPreserver.pow hT m

end DefsAndClosure

/-! ### Finite-Rank Moment Operators and Non-Representability of the Identity -/

section FiniteMomentRank

variable {n : ℕ}

/-- Finite-rank linear operator $f \mapsto \sum_{i=1}^k l_i(f)\, p_i$ on `MvPolynomial (Fin n) ℝ`
determined by $k$ linear functionals $l_i$ and $k$ polynomials $p_i$. -/
def finiteMomentRankOp {k : ℕ}
    (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
    (p : Fin k → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun f := ∑ i : Fin k, l i f • p i
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_smul, Finset.smul_sum]

theorem finiteMomentRankOp_def {k : ℕ}
    (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
    (p : Fin k → MvPolynomial (Fin n) ℝ) :
    ⇑(finiteMomentRankOp l p) = fun f ↦ ∑ i : Fin k, l i f • p i := by rfl

@[simp, grind =]
theorem finiteMomentRankOp_apply {k : ℕ}
    (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
    (p : Fin k → MvPolynomial (Fin n) ℝ) (f : MvPolynomial (Fin n) ℝ) :
    finiteMomentRankOp l p f = ∑ i : Fin k, l i f • p i := by rfl

/-- Any finite-rank operator $\sum_{i=1}^k l_i(\cdot)\, p_i$ built from $K$-moment functionals
$l_i$ and polynomials $p_i \in \mathrm{Pos}(K)$ is a $K$-positivity preserver. -/
theorem isKPositivityPreserver_finiteMomentRankOp {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)}
    {p : Fin k → MvPolynomial (Fin n) ℝ}
    (hl : ∀ i : Fin k, IsKMomentFunctional K (l i))
    (hp : ∀ i : Fin k, p i ∈ euclidPosCone K) :
    IsKPositivityPreserver K (finiteMomentRankOp l p) := by
  rw [isKPositivityPreserver_iff]
  intro f hf
  rw [finiteMomentRankOp_apply]
  exact sum_mem_euclidPosCone fun i _ ↦
    smul_mem_euclidPosCone ((hl i).nonneg_of_mem_euclidPosCone hf) (hp i)

/-- Any finite-rank operator $\sum_{i=1}^k l_i(\cdot)\, p_i$ built from $\mathbb{R}^n$-moment
functionals $l_i$ and globally nonnegative polynomials $p_i$ is a positivity preserver. -/
theorem isPositivityPreserver_finiteMomentRankOp {k : ℕ}
    {l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)}
    {p : Fin k → MvPolynomial (Fin n) ℝ}
    (hl : ∀ i : Fin k, IsKMomentFunctional Set.univ (l i))
    (hp : ∀ i : Fin k, p i ∈ euclidPosCone Set.univ) :
    IsPositivityPreserver (finiteMomentRankOp l p) := by
  exact isKPositivityPreserver_finiteMomentRankOp hl hp

/-- The range of `finiteMomentRankOp l p` is contained in the $\mathbb{R}$-linear span of
`{p 0, ..., p (k - 1)}`. -/
theorem range_finiteMomentRankOp_le_span {k : ℕ}
    (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
    (p : Fin k → MvPolynomial (Fin n) ℝ) :
    LinearMap.range (finiteMomentRankOp l p) ≤ Submodule.span ℝ (Set.range p) := by
  rintro _ ⟨f, rfl⟩
  rw [finiteMomentRankOp_apply]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Every operator of the form `finiteMomentRankOp l p` has a finite-dimensional range over
$\mathbb{R}$. -/
instance finite_range_finiteMomentRankOp {k : ℕ}
    (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
    (p : Fin k → MvPolynomial (Fin n) ℝ) :
    Module.Finite ℝ (LinearMap.range (finiteMomentRankOp l p)) := by
  have hspan : Module.Finite ℝ (Submodule.span ℝ (Set.range p)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range p)
  exact Module.Finite.of_injective
    (Submodule.inclusion (range_finiteMomentRankOp_le_span l p))
    (Submodule.inclusion_injective (range_finiteMomentRankOp_le_span l p))

/-- No linear operator on `MvPolynomial (Fin n) ℝ` whose range is infinite-dimensional over
$\mathbb{R}$ admits a representation of the form `finiteMomentRankOp l p`. -/
theorem not_exists_finiteMomentRankOp_of_not_finite_range
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : ¬ Module.Finite ℝ (LinearMap.range T)) :
    ¬ ∃ (k : ℕ) (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
        (p : Fin k → MvPolynomial (Fin n) ℝ),
      T = finiteMomentRankOp l p := by
  rintro ⟨k, l, p, rfl⟩
  exact hT inferInstance

/-- When $n > 0$, the polynomial ring `MvPolynomial (Fin n) ℝ` is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finite_mvPolynomial_of_pos (hn : 0 < n) :
    ¬ Module.Finite ℝ (MvPolynomial (Fin n) ℝ) := by
  intro hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := MvPolynomial (Fin n) ℝ)
  let D : ℕ := s.sup MvPolynomial.totalDegree
  have hdeg_le : ∀ f : MvPolynomial (Fin n) ℝ, f.totalDegree ≤ D := by
    intro f
    have hf : f ∈ Submodule.span ℝ (s : Set (MvPolynomial (Fin n) ℝ)) := by
      rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction (fun g hg ↦ Finset.le_sup (Finset.mem_coe.mp hg))
      (by simp) (fun g₁ g₂ _ _ hg₁ hg₂ ↦ (totalDegree_add g₁ g₂).trans (max_le hg₁ hg₂))
      (fun c g _ hg ↦ (totalDegree_smul_le c g).trans hg) hf
  let i₀ : Fin n := ⟨0, hn⟩
  have hmon : (monomial (Finsupp.single i₀ (D + 1)) (1 : ℝ)).totalDegree = D + 1 := by
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_single_index rfl]
  have hbad := hdeg_le (monomial (Finsupp.single i₀ (D + 1)) 1)
  omega

/-- For $n > 0$ and any $k \in \mathbb{N}$, functionals $l_i$, and polynomials $p_i$, the identity
operator on `MvPolynomial (Fin n) ℝ` is never equal to `finiteMomentRankOp l p`. -/
theorem ne_finiteMomentRankOp_id (hn : 0 < n) {k : ℕ}
    (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ))
    (p : Fin k → MvPolynomial (Fin n) ℝ) :
    (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) ≠
      finiteMomentRankOp l p := by
  intro hid
  have htop : ¬ Module.Finite ℝ
      (LinearMap.range (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)) := by
    intro hfin
    rw [LinearMap.range_id] at hfin
    exact not_finite_mvPolynomial_of_pos hn
      (Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule ℝ (MvPolynomial (Fin n) ℝ)) rfl))
  exact not_exists_finiteMomentRankOp_of_not_finite_range htop ⟨k, l, p, hid⟩

/-- When $n > 0$, although the identity operator on `MvPolynomial (Fin n) ℝ` is a positivity
preserver, it cannot be written as a finite sum $\sum_{i=1}^k l_i(\cdot)\, p_i$ with globally
nonnegative polynomials $p_i \in \mathrm{Pos}(\mathbb{R}^n)$ and $\mathbb{R}^n$-moment functionals
$l_i$. -/
theorem not_exists_finiteMomentRankOp_eq_id (hn : 0 < n) :
    ¬ ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ)
        (l : Fin k → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)),
      (∀ i : Fin k, p i ∈ euclidPosCone Set.univ) ∧
      (∀ i : Fin k, IsKMomentFunctional Set.univ (l i)) ∧
      (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) =
        finiteMomentRankOp l p := by
  rintro ⟨k, p, l, _, _, hid⟩
  exact ne_finiteMomentRankOp_id hn l p hid

/-- Sharpness of the hypothesis $0 < n$ in `not_exists_finiteMomentRankOp_eq_id`: when $n = 0$, the
identity operator on `MvPolynomial (Fin 0) ℝ` does admit a rank-$1$ representation with a
nonnegative polynomial and a moment functional on `EuclideanSpace ℝ (Fin 0)`. -/
theorem exists_finiteMomentRankOp_eq_id_zero :
    ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin 0) ℝ)
        (l : Fin k → (MvPolynomial (Fin 0) ℝ →ₗ[ℝ] ℝ)),
      (∀ i : Fin k, p i ∈ euclidPosCone Set.univ) ∧
      (∀ i : Fin k, IsKMomentFunctional Set.univ (l i)) ∧
      (LinearMap.id : MvPolynomial (Fin 0) ℝ →ₗ[ℝ] MvPolynomial (Fin 0) ℝ) =
        finiteMomentRankOp l p := by
  let L₀ : MvPolynomial (Fin 0) ℝ →ₗ[ℝ] ℝ := lcoeff ℝ 0
  refine ⟨1, fun _ ↦ 1, fun _ ↦ L₀, fun _ ↦ one_mem_euclidPosCone Set.univ, fun _ ↦ ?_, ?_⟩
  · refine isKMomentFunctional_iff.mpr
      ⟨Measure.dirac 0, isKMomentFunctionalMeasure_iff.mpr ⟨subset_univ _, ?_⟩⟩
    intro q
    have hq_const : ∀ x : EuclideanSpace ℝ (Fin 0), MvPolynomial.eval x q = L₀ q := fun x ↦ by
      conv_lhs => rw [MvPolynomial.as_sum q]
      have hsupp : q.support ⊆ {0} := fun α _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim α 0)
      rw [Finset.sum_subset hsupp (fun α _ hα ↦ by
        rw [notMem_support_iff.mp hα, monomial_zero])]
      simp [L₀]
    rw [IntegrableOn, Measure.restrict_univ]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, hq_const 0]
  · refine (basisMonomials (Fin 0) ℝ).ext fun α ↦ ?_
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    simp [L₀, monomial_zero']

end FiniteMomentRank

/-! ### Frozen-Point Constant-Coefficient Differential Operators $T_y$ -/

section FrozenDiffOp

variable {n : ℕ}

/-- For a polynomial family $q : (\mathrm{Fin}\;n \to_0 \mathbb{N}) \to \mathbb{R}[x_1,\dots,x_n]$
and a point $y \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$, the frozen-coefficient
linear differential operator $T_y = \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha(y)\, \partial^\alpha$
on `MvPolynomial (Fin n) ℝ`. -/
def frozenDiffOp (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  diffSeriesOp (fun α ↦ MvPolynomial.C (MvPolynomial.eval y (q α)))

theorem frozenDiffOp_def (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    frozenDiffOp q y = diffSeriesOp (fun α ↦ MvPolynomial.C (MvPolynomial.eval y (q α))) := by rfl

/-- For constant polynomial coefficients $q_\alpha = c_\alpha$, the frozen operator $T_y$ coincides
with $\sum_\alpha c_\alpha \partial^\alpha$ at every point $y$. -/
theorem frozenDiffOp_C (c : (Fin n →₀ ℕ) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    frozenDiffOp (fun α ↦ MvPolynomial.C (c α)) y =
      diffSeriesOp (fun α ↦ MvPolynomial.C (c α)) := by
  simp [frozenDiffOp_def]

theorem frozenDiffOp_apply (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    frozenDiffOp q y f =
      ∑ᶠ α : Fin n →₀ ℕ, MvPolynomial.C (MvPolynomial.eval y (q α)) * multiPDeriv α f := by
  rw [frozenDiffOp_def, diffSeriesOp_apply]

/-- Finite-sum expansion of `frozenDiffOp q y f` over `f.support.biUnion Finset.Iic`. -/
theorem frozenDiffOp_apply_eq_sum (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    frozenDiffOp q y f =
      ∑ α ∈ f.support.biUnion Finset.Iic,
        MvPolynomial.C (MvPolynomial.eval y (q α)) * multiPDeriv α f := by
  rw [frozenDiffOp_def, diffSeriesOp_apply_eq_sum]

/-- Pointwise evaluation of `frozenDiffOp q y f` at any $x \in \mathbb{R}^n$ as a finite sum. -/
theorem eval_frozenDiffOp_eq_sum (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (frozenDiffOp q y f) =
      ∑ α ∈ f.support.biUnion Finset.Iic,
        MvPolynomial.eval y (q α) * MvPolynomial.eval x (multiPDeriv α f) := by
  rw [frozenDiffOp_apply_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, eval_C]

/-- Pointwise evaluation of `diffSeriesOp q f` at any $x \in \mathbb{R}^n$ as a finite sum. -/
theorem eval_diffSeriesOp_eq_sum (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (diffSeriesOp q f) =
      ∑ α ∈ f.support.biUnion Finset.Iic,
        MvPolynomial.eval x (q α) * MvPolynomial.eval x (multiPDeriv α f) := by
  rw [diffSeriesOp_apply_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ map_mul _ _ _

/-- Evaluating the frozen operator $T_y f$ at the freeze point $y$ coincides with evaluating
$T f$ at $y$: $(T_y f)(y) = (T f)(y)$. -/
@[simp, grind =]
theorem eval_frozenDiffOp_self (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval y (frozenDiffOp q y f) = MvPolynomial.eval y (diffSeriesOp q f) := by
  rw [eval_frozenDiffOp_eq_sum, eval_diffSeriesOp_eq_sum]

end FrozenDiffOp

/-! ### Moment Characterization of $K$-Positivity Preservers and Borcea's Characterization -/

section Characterization

variable {n : ℕ}

/-- Membership in the translated Euclidean set $K - \{y\}$ holds if and only if $x + y \in K$. -/
theorem mem_sub_singleton_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} :
    x ∈ K - {y} ↔ x + y ∈ K := by
  rw [Set.sub_singleton, Set.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← hax, sub_add_cancel],
    fun hxy ↦ ⟨x + y, hxy, add_sub_cancel_right x y⟩⟩

/-- If $K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$ is closed, then its
translate $K - \{y\}$ is closed for every $y$. -/
theorem isClosed_sub_singleton {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsClosed (K - {y}) := by
  have heq : K - {y} = (fun x : EuclideanSpace ℝ (Fin n) ↦ x + y) ⁻¹' K := by
    ext x; exact mem_sub_singleton_iff
  rw [heq]
  exact hK.preimage (continuous_id.add continuous_const)

private lemma univ_sub_singleton (y : EuclideanSpace ℝ (Fin n)) :
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))) - {y} = Set.univ := by
  ext x; simp only [mem_sub_singleton_iff, mem_univ]

private def translatePoly (x₀ : EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.X i + MvPolynomial.C (x₀ i)) f

private lemma eval_translatePoly_pi (z : Fin n → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (translatePoly x₀ f) = MvPolynomial.eval (fun i ↦ z i + x₀ i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [translatePoly]
  | add p q hp hq =>
    rw [translatePoly, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    rw [translatePoly, map_mul, aeval_X, map_mul, eval_add, eval_X, eval_C, map_mul, eval_X]
    exact congrArg (· * (z i + x₀ i)) hp

private lemma eval_translatePoly (z x₀ : EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (translatePoly x₀ f) = MvPolynomial.eval (z + x₀) f :=
  eval_translatePoly_pi z x₀ f

private lemma translatePoly_neg_cancel (y : EuclideanSpace ℝ (Fin n))
    (g : MvPolynomial (Fin n) ℝ) :
    translatePoly y (translatePoly (-y) g) = g := by
  apply MvPolynomial.funext
  intro z
  rw [eval_translatePoly_pi, eval_translatePoly_pi]
  simp only [PiLp.neg_apply, add_neg_cancel_right]

private lemma translatePoly_mem_euclidPosCone_sub_singleton
    {K : Set (EuclideanSpace ℝ (Fin n))} (y : EuclideanSpace ℝ (Fin n))
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ euclidPosCone K) :
    translatePoly y f ∈ euclidPosCone (K - {y}) := by
  rw [mem_euclidPosCone_iff]
  intro x hx
  rw [eval_translatePoly]
  exact mem_euclidPosCone_iff.mp hf (x + y) (mem_sub_singleton_iff.mp hx)

private lemma translatePoly_neg_mem_euclidPosCone
    {K : Set (EuclideanSpace ℝ (Fin n))} (y : EuclideanSpace ℝ (Fin n))
    {g : MvPolynomial (Fin n) ℝ} (hg : g ∈ euclidPosCone (K - {y})) :
    translatePoly (-y) g ∈ euclidPosCone K := by
  rw [mem_euclidPosCone_iff]
  intro z hz
  rw [eval_translatePoly, ← sub_eq_add_neg]
  exact mem_euclidPosCone_iff.mp hg (z - y)
    (mem_sub_singleton_iff.mpr (by rwa [sub_add_cancel]))

private lemma translatePoly_eq_sum_monomial_multiPDeriv (x₀ : EuclideanSpace ℝ (Fin n))
    (f : MvPolynomial (Fin n) ℝ) :
    translatePoly x₀ f =
      ∑ α ∈ f.support.biUnion Finset.Iic,
        MvPolynomial.monomial α
          (MvPolynomial.eval x₀ (multiPDeriv α f) / (multiFactorial α : ℝ)) := by
  apply MvPolynomial.funext
  intro z
  let zE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm z
  have hzE : (zE : Fin n → ℝ) = z := rfl
  rw [← hzE, eval_translatePoly zE x₀ f, add_comm zE x₀,
    eval_add_euclideanSpace_eq_sum_multiPDeriv f x₀ zE, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [eval_monomial_eq_mul_euclidMonomialEval, euclidMonomialEval_apply]

private lemma rieszFunctional_translatePoly_eq_eval_frozenDiffOp
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y x₀ : EuclideanSpace ℝ (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    rieszFunctional
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) (translatePoly x₀ f) =
      MvPolynomial.eval x₀ (frozenDiffOp q y f) := by
  rw [translatePoly_eq_sum_monomial_multiPDeriv, map_sum, eval_frozenDiffOp_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [rieszFunctional_monomial, ← mul_assoc, div_mul_cancel₀ _ hfac, mul_comm]

/-- Characterization of $K$-positivity preservers in canonical differential form: for a closed set
$K \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$ and polynomial coefficients
$(q_\alpha)_{\alpha \in \mathbb{N}_0^n}$, the operator
$\sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \partial^\alpha$ is a $K$-positivity preserver if and
only if for every $y \in K$, the sequence $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$ is
a $(K - \{y\})$-moment sequence. -/
theorem isKPositivityPreserver_diffSeriesOp_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver K (diffSeriesOp q) ↔
      ∀ y ∈ K, IsKMomentSequence (K - {y})
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  constructor
  · intro hT y hy
    rw [isKMomentSequence_iff_rieszFunctional_nonneg (isClosed_sub_singleton hK y)]
    intro g hg
    have hf : translatePoly (-y) g ∈ euclidPosCone K :=
      translatePoly_neg_mem_euclidPosCone y hg
    have hTf : diffSeriesOp q (translatePoly (-y) g) ∈ euclidPosCone K := hT.apply_mem hf
    have hnonneg : 0 ≤ MvPolynomial.eval y (diffSeriesOp q (translatePoly (-y) g)) :=
      mem_euclidPosCone_iff.mp hTf y hy
    rwa [← translatePoly_neg_cancel y g, rieszFunctional_translatePoly_eq_eval_frozenDiffOp,
      eval_frozenDiffOp_self]
  · intro hmom
    rw [isKPositivityPreserver_iff]
    intro f hf
    rw [mem_euclidPosCone_iff]
    intro y hy
    have hL : IsKMomentFunctional (K - {y})
        (rieszFunctional (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α))) :=
      (isKMomentSequence_iff_isKMomentFunctional _ _).mp (hmom y hy)
    have hnonneg := hL.nonneg_of_mem_euclidPosCone
      (translatePoly_mem_euclidPosCone_sub_singleton y hf)
    rwa [rieszFunctional_translatePoly_eq_eval_frozenDiffOp, eval_frozenDiffOp_self] at hnonneg

/-- Characterization of a linear operator $T = \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha
\partial^\alpha$ as a $K$-positivity preserver on a closed set $K$ in terms of
$(K - \{y\})$-moment sequences $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$ for $y \in K$.
-/
theorem isKPositivityPreserver_iff_isKMomentSequence {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K)
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} (hT : T = diffSeriesOp q) :
    IsKPositivityPreserver K T ↔
      ∀ y ∈ K, IsKMomentSequence (K - {y})
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  subst hT
  exact isKPositivityPreserver_diffSeriesOp_iff hK q

/-- Intrinsic characterization of any $K$-positivity preserver $T$ on a closed set $K$ via its
canonical differential coefficients `canonicalCoeff T`. -/
theorem isKPositivityPreserver_iff_canonicalCoeff_isKMomentSequence
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver K T ↔
      ∀ y ∈ K, IsKMomentSequence (K - {y})
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (canonicalCoeff T α)) := by
  exact isKPositivityPreserver_iff_isKMomentSequence hK (diffSeriesOp_canonicalCoeff T).symm

/-- General integral representation of the frozen differential operator $T_y$: if $\mu_y$ is any
$S$-moment representing measure for $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$, then
for every evaluation point $x \in \mathbb{R}^n$ and polynomial $p$, $z \mapsto p(x + z)$ is
$\mu_y$-integrable and $(T_y p)(x) = \int p(x + z)\,d\mu_y(z)$. -/
theorem eval_frozenDiffOp_eq_integral {S : Set (EuclideanSpace ℝ (Fin n))}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    {μ_y : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure S
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y)
    (x : EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (x + z) p) μ_y ∧
      MvPolynomial.eval x (frozenDiffOp q y p) =
        ∫ z, MvPolynomial.eval (x + z) p ∂μ_y := by
  have hμL : IsKMomentFunctionalMeasure S
      (rieszFunctional (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α))) μ_y :=
    (isKMomentRepresentingMeasure_iff_rieszFunctional S _ μ_y).mp hμ
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval z (translatePoly x p)) =
      fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (x + z) p := by
    ext z; rw [eval_translatePoly, add_comm]
  refine ⟨hfun ▸ hμL.integrable (translatePoly x p), ?_⟩
  rw [← rieszFunctional_translatePoly_eq_eval_frozenDiffOp, hμL.eq_integral (translatePoly x p),
    hfun]

/-- If $\mu_y$ is a $(K - \{y\})$-moment representing measure for the sequence
$(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$, then for every polynomial $f$, the shifted
evaluation $x \mapsto f(x + y)$ is $\mu_y$-integrable and
$(T_y f)(y) = \int f(x + y)\,d\mu_y(x)$. -/
theorem eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    {μ_y : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure (K - {y})
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y)
    (f : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (x + y) f) μ_y ∧
      MvPolynomial.eval y (frozenDiffOp q y f) =
        ∫ x, MvPolynomial.eval (x + y) f ∂μ_y := by
  obtain ⟨hint, heq⟩ := eval_frozenDiffOp_eq_integral hμ y f
  have hcomm : (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (y + z) f) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (x + y) f := by
    ext x; rw [add_comm]
  exact ⟨hcomm ▸ hint, heq.trans (by rw [hcomm])⟩

/-- Pointwise integral formula $(T f)(y) = \int f(x + y)\,d\mu_y(x)$ for
$T = \sum_\alpha q_\alpha \partial^\alpha$ whenever $\mu_y$ represents the $(K - \{y\})$-moment
sequence $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$. -/
theorem eval_diffSeriesOp_eq_integral_of_isKMomentRepresentingMeasure
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    {μ_y : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure (K - {y})
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval y (diffSeriesOp q f) =
      ∫ x, MvPolynomial.eval (x + y) f ∂μ_y := by
  rw [← eval_frozenDiffOp_self]
  exact (eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure hμ f).2

/-- **Borcea's Characterization of $\mathbb{R}^n$-Positivity Preservers**: a differential series
operator $\sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \partial^\alpha$ on `MvPolynomial (Fin n) ℝ`
is a positivity preserver on $\mathbb{R}^n$ if and only if for every $y \in \mathbb{R}^n$, the
sequence $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$ is an $\mathbb{R}^n$-moment
sequence. -/
theorem isPositivityPreserver_diffSeriesOp_iff
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    IsPositivityPreserver (diffSeriesOp q) ↔
      ∀ y : EuclideanSpace ℝ (Fin n), IsKMomentSequence Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  rw [isPositivityPreserver_def, isKPositivityPreserver_diffSeriesOp_iff isClosed_univ q]
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ ?_⟩
  · simpa [univ_sub_singleton y] using h y (mem_univ y)
  · simpa [univ_sub_singleton y] using h y

/-- **Borcea's Characterization** for an explicit linear operator $T$ with differential series
representation $T = \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \partial^\alpha$. -/
theorem isPositivityPreserver_iff_isKMomentSequence
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} (hT : T = diffSeriesOp q) :
    IsPositivityPreserver T ↔
      ∀ y : EuclideanSpace ℝ (Fin n), IsKMomentSequence Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  subst hT
  exact isPositivityPreserver_diffSeriesOp_iff q

/-- **Borcea's Characterization** stated directly in terms of `canonicalCoeff T`. -/
theorem isPositivityPreserver_iff_canonicalCoeff_isKMomentSequence
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsPositivityPreserver T ↔
      ∀ y : EuclideanSpace ℝ (Fin n), IsKMomentSequence Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (canonicalCoeff T α)) := by
  exact isPositivityPreserver_iff_isKMomentSequence (diffSeriesOp_canonicalCoeff T).symm

/-- Specialization of Borcea's characterization to constant-coefficient differential operators
$\sum_{\alpha \in \mathbb{N}_0^n} c_\alpha \partial^\alpha$: such an operator preserves global
positivity on $\mathbb{R}^n$ if and only if $(\alpha!\, c_\alpha)_{\alpha \in \mathbb{N}_0^n}$ is
an $\mathbb{R}^n$-moment sequence. -/
theorem isPositivityPreserver_diffSeriesOp_C_iff (c : (Fin n →₀ ℕ) → ℝ) :
    IsPositivityPreserver (diffSeriesOp (fun α ↦ MvPolynomial.C (c α))) ↔
      IsKMomentSequence Set.univ (fun α ↦ (multiFactorial α : ℝ) * c α) := by
  rw [isPositivityPreserver_diffSeriesOp_iff]
  simp only [eval_C]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Integrability of $z \mapsto p(x + z)$ under any $\mathbb{R}^n$-moment representing measure
$\mu_y$ of $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$. -/
theorem integrable_eval_add_univ
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    {μ_y : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y)
    (x : EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (x + z) p) μ_y := by
  exact (eval_frozenDiffOp_eq_integral hμ x p).1

/-- Integral representation of $T_y$ in Borcea's characterization: for every $y, x \in
\mathbb{R}^n$, polynomial $p \in \mathbb{R}[x_1,\dots,x_n]$, and $\mathbb{R}^n$-moment
representing measure $\mu_y$ of $(\alpha!\, q_\alpha(y))_{\alpha \in \mathbb{N}_0^n}$,
$(T_y p)(x) = \int_{\mathbb{R}^n} p(x + z)\,d\mu_y(z)$. -/
theorem eval_frozenDiffOp_eq_integral_univ
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    {μ_y : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y)
    (x : EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (frozenDiffOp q y p) =
      ∫ z, MvPolynomial.eval (x + z) p ∂μ_y := by
  exact (eval_frozenDiffOp_eq_integral hμ x p).2

/-- Negative benchmark: first-order partial differentiation $\partial_i$ is never a positivity
preserver on $\mathbb{R}[x_1,\dots,x_n]$. -/
theorem not_isPositivityPreserver_pderiv (i : Fin n) :
    ¬ IsPositivityPreserver ((pderiv (R := ℝ) i).toLinearMap) := by
  intro hpos
  let p : MvPolynomial (Fin n) ℝ := (MvPolynomial.X i - 1) ^ 2
  have hp : p ∈ euclidPosCone Set.univ := sq_mem_euclidPosCone Set.univ _
  have hTp := mem_euclidPosCone_iff.mp (hpos.apply_mem hp) 0 (mem_univ 0)
  have hcalc : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin n))
      ((pderiv (R := ℝ) i).toLinearMap p) = -2 := by
    calc MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin n)) ((pderiv (R := ℝ) i).toLinearMap p)
        = (-1 : ℝ) + -1 := by simp [p, sq, Derivation.leibniz]
      _ = -2 := by norm_num
  linarith

end Characterization

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

section NondegenerateWitnesses

/-- **Non-degenerate finite-rank moment $K$-positivity preserver witness**: for $n = 1$ on the
proper closed half-line $K = \{x : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;1) \mid
0 \le x\;0\}$ with the constant-$1$ Riesz moment functional $l_0$ and positive polynomial
$p_0 = x_0^2 + 1$, the rank-$1$ operator $f \mapsto l_0(f)\, p_0$ is a $K$-positivity preserver
that is neither zero nor the identity. -/
theorem exists_nondegenerate_finiteMomentRankOp :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1)))
      (l : Fin 1 → (MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ))
      (p : Fin 1 → MvPolynomial (Fin 1) ℝ),
      IsClosed K ∧ K.Nonempty ∧ K ≠ Set.univ ∧
      (∀ i : Fin 1, IsKMomentFunctional K (l i)) ∧
      (∀ i : Fin 1, p i ∈ euclidPosCone K) ∧
      IsKPositivityPreserver K (finiteMomentRankOp l p) ∧
      finiteMomentRankOp l p ≠ 0 ∧
      finiteMomentRankOp l p ≠ LinearMap.id := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₀
  let s : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ 1
  let l : Fin 1 → (MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ) := fun _ ↦ rieszFunctional s
  let p : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2 + 1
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
  have hKc : μ Kᶜ = 0 := by simp [μ, hx₀_mem]
  have hsupp : Measure.support μ ⊆ K :=
    (support_subset_iff_measure_compl_eq_zero hK_closed μ).mpr hKc
  have hrestrict : μ.restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hKc)
  have hrep : IsKMomentRepresentingMeasure K s μ := by
    rw [isKMomentRepresentingMeasure_iff]
    refine ⟨hsupp, fun α ↦ ?_⟩
    rw [IntegrableOn, hrestrict]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, euclidMonomialEval_apply, Fin.prod_univ_one, hx₀_eq, one_pow]
  have hl : ∀ i : Fin 1, IsKMomentFunctional K (l i) := fun _ ↦
    isKMomentFunctional_iff.mpr
      ⟨μ, (isKMomentRepresentingMeasure_iff_rieszFunctional K s μ).mp hrep⟩
  have hp : ∀ i : Fin 1, p i ∈ euclidPosCone K := by
    intro _
    rw [mem_euclidPosCone_iff]
    intro x _
    simp only [p, map_add, map_pow, MvPolynomial.eval_X, map_one]
    positivity
  have hpres : IsKPositivityPreserver K (finiteMomentRankOp l p) :=
    isKPositivityPreserver_finiteMomentRankOp hl hp
  have hne_zero : finiteMomentRankOp l p ≠ 0 := by
    intro h0
    have h1 : finiteMomentRankOp l p 1 = 0 := by rw [h0, LinearMap.zero_apply]
    have hval : finiteMomentRankOp l p 1 = MvPolynomial.X 0 ^ 2 + 1 := by
      rw [finiteMomentRankOp_apply, Fin.sum_univ_one]
      have hone : (1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.monomial 0 1 := by simp
      nth_rw 1 [hone]
      rw [rieszFunctional_monomial, mul_one, one_smul]
    rw [hval] at h1
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) h1
    simp at hev
  have hne_id : finiteMomentRankOp l p ≠ LinearMap.id :=
    (ne_finiteMomentRankOp_id (by decide : 0 < 1) l p).symm
  exact ⟨K, l, p, hK_closed, hK_nonempty, hK_ne_univ, hl, hp, hpres, hne_zero, hne_id⟩

/-- **Non-degenerate frozen differential operator and integral representation witness**: for
$n = 1$ on $K = \{x : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;1) \mid 0 \le x\;0\}$
with $y = e_0$, $q_\alpha = (\alpha!)^{-1}$, and $\mu_y = \delta_{e_0}$, the translation operator
$T = \sum_\alpha (\alpha!)^{-1} \partial^\alpha$ preserves both $\mathrm{Pos}(K)$ and
$\mathrm{Pos}(\mathbb{R})$, is neither zero nor the identity, admits $\mu_y$ as both a
$(K - \{y\})$-moment and $\mathbb{R}$-moment representing measure, satisfies
$(T_y f)(y) = \int f(x + y)\,d\mu_y(x)$ for all polynomials $f$, and satisfies
$(T_y(x_0^2 + 1))(y) > 0$. -/
theorem exists_nondegenerate_frozenDiffOp_integral :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1)))
      (q : (Fin 1 →₀ ℕ) → MvPolynomial (Fin 1) ℝ)
      (y : EuclideanSpace ℝ (Fin 1))
      (μ_y : Measure (EuclideanSpace ℝ (Fin 1))),
      IsClosed K ∧ K.Nonempty ∧ K ≠ Set.univ ∧ y ∈ K ∧
      IsKPositivityPreserver K (diffSeriesOp q) ∧
      IsPositivityPreserver (diffSeriesOp q) ∧
      diffSeriesOp q ≠ 0 ∧
      diffSeriesOp q ≠ LinearMap.id ∧
      IsKMomentRepresentingMeasure (K - {y})
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y ∧
      IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) μ_y ∧
      (∀ f : MvPolynomial (Fin 1) ℝ,
        MvPolynomial.eval y (frozenDiffOp q y f) =
          ∫ x, MvPolynomial.eval (x + y) f ∂μ_y) ∧
      0 < MvPolynomial.eval y (frozenDiffOp q y (MvPolynomial.X 0 ^ 2 + 1)) := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let q : (Fin 1 →₀ ℕ) → MvPolynomial (Fin 1) ℝ :=
    fun α ↦ MvPolynomial.C ((multiFactorial α : ℝ)⁻¹)
  let μ_y : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hy_eq : y 0 = 1 := by simp [y]
  have hy_mem : y ∈ K := by simp [K, hy_eq]
  have hK_nonempty : K.Nonempty := ⟨y, hy_mem⟩
  have hK_ne_univ : K ≠ Set.univ := by
    intro hKu
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
    have hy₀ : y₀ ∈ K := hKu ▸ Set.mem_univ y₀
    have hy₀_eq : y₀ 0 = -1 := by simp [y₀]
    have hle : (0 : ℝ) ≤ -1 := by simpa [K, hy₀_eq] using hy₀
    linarith
  have hcoeff_eq : ∀ (z : EuclideanSpace ℝ (Fin 1)) (α : Fin 1 →₀ ℕ),
      (multiFactorial α : ℝ) * MvPolynomial.eval z (q α) = 1 := by
    intro z α
    have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    simp [q, mul_inv_cancel₀ hfac]
  have hrep_sub : ∀ z ∈ K,
      IsKMomentRepresentingMeasure (K - {z})
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval z (q α)) μ_y := by
    intro z hz
    have hz0 : 0 ≤ z 0 := hz
    have hy_sub : y ∈ K - {z} := by
      rw [mem_sub_singleton_iff]
      change 0 ≤ (y + z) 0
      rw [PiLp.add_apply, hy_eq]
      linarith
    have hKc : μ_y (K - {z})ᶜ = 0 := by
      rw [Measure.dirac_apply' y (isClosed_sub_singleton hK_closed z).isOpen_compl.measurableSet,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy_sub)]
    have hsupp : Measure.support μ_y ⊆ K - {z} :=
      (support_subset_iff_measure_compl_eq_zero (isClosed_sub_singleton hK_closed z) μ_y).mpr hKc
    have hrestrict : μ_y.restrict (K - {z}) = μ_y :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hKc)
    rw [isKMomentRepresentingMeasure_iff]
    refine ⟨hsupp, fun α ↦ ?_⟩
    rw [IntegrableOn, hrestrict, hcoeff_eq z α]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, euclidMonomialEval_apply, Fin.prod_univ_one, hy_eq, one_pow]
  have hrep_univ : ∀ z : EuclideanSpace ℝ (Fin 1),
      IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval z (q α)) μ_y := by
    intro z
    rw [isKMomentRepresentingMeasure_iff]
    refine ⟨Set.subset_univ _, fun α ↦ ?_⟩
    rw [IntegrableOn, Measure.restrict_univ, hcoeff_eq z α]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, euclidMonomialEval_apply, Fin.prod_univ_one, hy_eq, one_pow]
  have hrep_y_sub := hrep_sub y hy_mem
  have hrep_y_univ := hrep_univ y
  have hK_pres : IsKPositivityPreserver K (diffSeriesOp q) := by
    rw [isKPositivityPreserver_diffSeriesOp_iff hK_closed q]
    simp_rw [isKMomentSequence_iff]
    exact fun z hz ↦ ⟨μ_y, hrep_sub z hz⟩
  have huniv_pres : IsPositivityPreserver (diffSeriesOp q) := by
    rw [isPositivityPreserver_diffSeriesOp_iff q]
    simp_rw [isKMomentSequence_iff]
    exact fun z ↦ ⟨μ_y, hrep_univ z⟩
  have hint_eq : ∀ f : MvPolynomial (Fin 1) ℝ,
      MvPolynomial.eval y (frozenDiffOp q y f) =
        ∫ x, MvPolynomial.eval (x + y) f ∂μ_y := fun f ↦
    (eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure hrep_y_sub f).2
  have hX0 : diffSeriesOp q (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
    have hX_mon : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
      rw [← pow_one (MvPolynomial.X (0 : Fin 1)), MvPolynomial.X_pow_eq_monomial]
    have hIic : Finset.Iic (Finsupp.single (0 : Fin 1) 1) = {0, Finsupp.single 0 1} := by
      ext α
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, Finsupp.le_def,
        Finsupp.ext_iff, Fin.forall_fin_one, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_same]
      omega
    have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    rw [hX_mon, diffSeriesOp_monomial, hIic, Finset.sum_pair hne]
    simp [q, multiFactorial_zero, multiFactorial_single, map_one]
  have hne_zero : diffSeriesOp q ≠ 0 := by
    intro h0
    have h1 : diffSeriesOp q (MvPolynomial.X 0) = 0 := by rw [h0, LinearMap.zero_apply]
    rw [hX0] at h1
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) h1
    simp at hev
  have hne_id : diffSeriesOp q ≠ LinearMap.id := by
    intro hid
    have h1 : diffSeriesOp q (MvPolynomial.X 0) = MvPolynomial.X 0 := by
      rw [hid, LinearMap.id_apply]
    rw [hX0] at h1
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) h1
    simp at hev
  have hpos_eval : 0 < MvPolynomial.eval y (frozenDiffOp q y (MvPolynomial.X 0 ^ 2 + 1)) := by
    rw [hint_eq (MvPolynomial.X 0 ^ 2 + 1), integral_dirac]
    simp only [map_add, map_pow, MvPolynomial.eval_X, map_one, PiLp.add_apply, hy_eq]
    norm_num
  exact ⟨K, q, y, μ_y, hK_closed, hK_nonempty, hK_ne_univ, hy_mem, hK_pres, huniv_pres,
    hne_zero, hne_id, hrep_y_sub, hrep_y_univ, hint_eq, hpos_eval⟩

end NondegenerateWitnesses

end Papers.arxiv_2602_00967

end
