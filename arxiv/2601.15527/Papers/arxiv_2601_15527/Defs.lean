module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Palindromicity
   of multivariate Eulerian polynomials", arXiv:2601.15527, https://arxiv.org/abs/2601.15527.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_15527/README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.BooleanFunction.MultilinearDegree
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finset.Sort

/-!
# Core Definitions and Univariate Eulerian Palindromicity

This module establishes the core polynomial and permutation-statistic definitions for the
formalization of Alejandro González Nevado, *Palindromicity of multivariate Eulerian polynomials*
(`arXiv:2601.15527v1`, `main.tex`), built on canonical carriers from
`Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

- `Papers.arxiv_2601_15527.univariateEulerianPoly`: the $n$-th univariate Eulerian polynomial
  $a_n(x) = \sum_{\sigma \in \mathfrak{S}_{n+1}} x^{\mathrm{des}(\sigma)}$.
- `Papers.arxiv_2601_15527.reverse_univariateEulerianPoly` and
  `Papers.arxiv_2601_15527.isSelfReciprocal_univariateEulerianPoly`: palindromicity of univariate
  Eulerian polynomials ($a_n = \mathrm{rec}(a_n)$).
- `Papers.arxiv_2601_15527.eulerianAscentDescentPoly`,
  `Papers.arxiv_2601_15527.multivariateEulerianPoly`, and
  `Papers.arxiv_2601_15527.activeEulerianPoly`: the descents-ascents Eulerian polynomial
  $A_n(\mathbf{x}, \mathbf{y})$, the descents Eulerian polynomial $A_n(x_1, \dots, x_{n+1})$
  (including the ghost variable $x_1$), and its active-variable presentation
  $A_n(x_2, \dots, x_{n+1})$.
- `Papers.arxiv_2601_15527.cofactorExponent`, `Papers.arxiv_2601_15527.cofactorMonomial`,
  `Papers.arxiv_2601_15527.mvReciprocal`, `Papers.arxiv_2601_15527.IsStrictlyInAllVars`, and
  `Papers.arxiv_2601_15527.IsMonomialMaximal`: multivariate reciprocal polynomials and
  monomialmaximality.
- `Papers.arxiv_2601_15527.mirrorTuple`, `Papers.arxiv_2601_15527.conditionedPerms`, and
  `Papers.arxiv_2601_15527.IsMirrorPalindromic`: variable reversal, conditioned permutation sets
  $A^{a \to b}$, and mirrorpalindromicity.
- `Papers.arxiv_2601_15527.exactDescentSet`, `Papers.arxiv_2601_15527.subsetDescentSet`,
  `Papers.arxiv_2601_15527.alphaOp`, `Papers.arxiv_2601_15527.hatFactorial`,
  `Papers.arxiv_2601_15527.tauMap`, `Papers.arxiv_2601_15527.tauSet`,
  `Papers.arxiv_2601_15527.excedanceTopSet`, and `Papers.arxiv_2601_15527.exactExcedanceSet`:
  combinatorial descent-top and excedance-top sets and counting operators.
- `Papers.arxiv_2601_15527.IsCompleteMultiaffine` and
  `Papers.arxiv_2601_15527.IsDegreeCompleteMultiaffine`: completeness and degree-completeness of
  multiaffine polynomials.

## Source correspondence

- `main.tex:151-153` (Univariate Eulerian polynomials): `univariateEulerianPoly`.
- `main.tex:157-160`, `\label{dtat}` (Tops sets): `Equiv.Perm.descentTopSet`,
  `Equiv.Perm.ascentTopSet`, `zero_notMem_descentTopSet`, `zero_notMem_ascentTopSet`.
- `main.tex:164-169`, `\label{multieulerian}` (Descents-ascents and descents Eulerian polynomials):
  `eulerianAscentDescentPoly`, `multivariateEulerianPoly`, `activeEulerianPoly`.
- `main.tex:175-193` (Reciprocal polynomial, palindromicity, and univariate Eulerian symmetry):
  `Polynomial.reverse`, `Polynomial.IsSelfReciprocal`, `reverse_univariateEulerianPoly`,
  `isSelfReciprocal_univariateEulerianPoly`.
- `main.tex:201-216`, `\label{reciprocal}`, `\label{monomax}`: `cofactorMonomial`, `mvReciprocal`,
  `IsStrictlyInAllVars`, `IsMonomialMaximal`.
- `main.tex:255-263` (Mirrors, conditioned permutations, mirrorpalindromicity): `mirrorTuple`,
  `conditionedPerms`, `IsMirrorPalindromic`.
- `main.tex:281-302`, `\label{rns}`, `\label{defe}`: `exactDescentSet`, `subsetDescentSet`,
  `alphaOp`, `hatFactorial`.
- `main.tex:382-384`, `\label{Riordanremark}`: `excedanceTopSet`, `excedanceTopNatSet`,
  `exactExcedanceSet`.
- `main.tex:398-400` (Completeness and degree-completeness): `IsCompleteMultiaffine`,
  `IsDegreeCompleteMultiaffine`.
-/

public section

namespace Papers.arxiv_2601_15527

open Polynomial MvPolynomial Equiv

/-- A multivariate polynomial is multilinear (multiaffine) if every variable appears with degree at
most `1` in every monomial in its support. -/
def IsMultilinear {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) : Prop :=
  ∀ m ∈ p.support, ∀ i, m i ≤ 1

theorem isMultilinear_iff {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} :
    IsMultilinear p ↔ ∀ m ∈ p.support, ∀ i, m i ≤ 1 :=
  Iff.rfl

theorem isMultilinear_sum {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ x ∈ s, IsMultilinear (f x)) :
    IsMultilinear (∑ x ∈ s, f x) := by
  classical
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact hf x hx m (MvPolynomial.mem_support_iff.mpr hfx) i

theorem IsMultilinear.mul_C_left {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : IsMultilinear p) (c : R) : IsMultilinear (MvPolynomial.C c * p) := by
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)) i

/-! ### Section 1 & Section 2: Univariate Eulerian polynomials and palindromicity -/

/-- The $n$-th univariate Eulerian polynomial
$a_n(x) = \sum_{\sigma \in \mathfrak{S}_{n+1}} x^{\mathrm{des}(\sigma)}$ over a commutative
semiring $R$. -/
noncomputable def univariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ σ : Perm (Fin (n + 1)), (Polynomial.X : R[X]) ^ σ.descentCount

theorem univariateEulerianPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    univariateEulerianPoly R n =
      ∑ σ : Perm (Fin (n + 1)), (Polynomial.X : R[X]) ^ σ.descentCount := by
  rfl

/-- `univariateEulerianPoly R n` agrees with the homogeneous `Equiv.Perm.eulerianPoly` evaluated at
`(X, 1)` in degree `n + 1`. -/
theorem univariateEulerianPoly_eq_eulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    univariateEulerianPoly R n = Perm.eulerianPoly (Polynomial.X : R[X]) 1 (n + 1) := by
  simp [univariateEulerianPoly, Perm.eulerianPoly_def]

/-- `univariateEulerianPoly R n` coincides with `Polynomial.hirzebruchEulerianPoly R (n + 1)`. -/
theorem univariateEulerianPoly_eq_hirzebruchEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    univariateEulerianPoly R n = Polynomial.hirzebruchEulerianPoly R (n + 1) := by
  rw [univariateEulerianPoly_eq_eulerianPoly,
    ← Polynomial.hirzebruchEulerianPoly_eq_eulerianPoly R (Nat.succ_pos n)]

@[simp]
theorem coeff_univariateEulerianPoly (R : Type*) [CommSemiring R] (n k : ℕ) :
    (univariateEulerianPoly R n).coeff k = ((n + 1).eulerianNumber k : R) := by
  rw [univariateEulerianPoly_eq_hirzebruchEulerianPoly,
    Polynomial.coeff_hirzebruchEulerianPoly_of_pos R (Nat.succ_pos n) k]

@[simp]
theorem natDegree_univariateEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    (univariateEulerianPoly R n).natDegree = n := by
  rw [univariateEulerianPoly_eq_hirzebruchEulerianPoly,
    Polynomial.natDegree_hirzebruchEulerianPoly R (Nat.succ_pos n)]
  rfl

private lemma reflect_finset_sum {R ι : Type*} [Semiring R] (N : ℕ) (s : Finset ι)
    (f : ι → R[X]) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.reflect_add, ih, Finset.sum_insert ha]

/-- Combinatorial proof via right-multiplication by the order-reversing involution `Fin.revPerm`
that reflecting $a_n(x)$ in degree $n$ fixes $a_n(x)$. -/
theorem reflect_univariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (univariateEulerianPoly R n).reflect n = univariateEulerianPoly R n := by
  rw [univariateEulerianPoly_def, reflect_finset_sum]
  have hbij : ∑ σ : Perm (Fin (n + 1)),
      Polynomial.reflect n ((Polynomial.X : R[X]) ^ σ.descentCount) =
      ∑ σ : Perm (Fin (n + 1)),
        (Polynomial.X : R[X]) ^ (σ * Fin.revPerm).descentCount := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hle : σ.descentCount ≤ n := by
      simpa using σ.descentCount_le_pred
    have hrev : (σ * Fin.revPerm).descentCount = n - σ.descentCount := by
      have hadd := σ.descentCount_mul_revPerm_add
      omega
    rw [Polynomial.reflect_monomial, Polynomial.revAt_le hle, hrev]
  rw [hbij]
  exact Equiv.sum_comp (Equiv.mulRight Fin.revPerm)
    (fun τ : Perm (Fin (n + 1)) ↦ (Polynomial.X : R[X]) ^ τ.descentCount)

/-- Palindromicity of univariate Eulerian polynomials ($a_n = \mathrm{rec}(a_n)$), proved directly
from the descent-complementarity bijection $\sigma \mapsto \sigma \circ \mathrm{rev}$ on
$\mathfrak{S}_{n+1}$. -/
theorem reverse_univariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (univariateEulerianPoly R n).reverse = univariateEulerianPoly R n := by
  nontriviality R
  ext k
  rw [Polynomial.coeff_reverse, natDegree_univariateEulerianPoly]
  have hk := congr_arg (fun p : R[X] ↦ p.coeff k) (reflect_univariateEulerianPoly R n)
  simpa [Polynomial.coeff_reflect] using hk

/-- Univariate Eulerian polynomials are palindromic (`Polynomial.IsSelfReciprocal`). -/
theorem isSelfReciprocal_univariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (univariateEulerianPoly R n).IsSelfReciprocal :=
  Polynomial.isSelfReciprocal_iff.mpr (reverse_univariateEulerianPoly R n)

/-! ### Section 1: Descent/ascent top sets and multivariate Eulerian polynomials -/

/-- The minimum element `0 : Fin (n + 1)` (representing $1 \in [n+1]$) is never a descent top. -/
theorem zero_notMem_descentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ σ.descentTopSet := by
  rw [Perm.mem_descentTopSet_iff]
  rintro ⟨i, hi, h0, hlt⟩
  rw [h0] at hlt
  exact Fin.not_lt_zero _ hlt

/-- The minimum element `0 : Fin (n + 1)` (representing $1 \in [n+1]$) is never an ascent top. -/
theorem zero_notMem_ascentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ σ.ascentTopSet := by
  rw [Perm.mem_ascentTopSet_iff]
  rintro ⟨i, hi, h0, hlt⟩
  rw [h0] at hlt
  exact Fin.not_lt_zero _ hlt

/-- Active descent-top indices in `Fin n`, recording which of the $n$ non-minimum values
`j.succ` ($2, \dots, n+1$ in $1$-based notation) lie in `σ.descentTopSet`. -/
def activeDescentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.succ ∈ σ.descentTopSet

theorem activeDescentTopSet_def {n : ℕ} (σ : Perm (Fin (n + 1))) :
    activeDescentTopSet σ = Finset.univ.filter fun j : Fin n ↦ j.succ ∈ σ.descentTopSet := by
  rfl

@[simp]
theorem mem_activeDescentTopSet_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j ∈ activeDescentTopSet σ ↔ j.succ ∈ σ.descentTopSet := by
  simp [activeDescentTopSet]

@[simp]
theorem map_succEmb_activeDescentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (activeDescentTopSet σ).map (Fin.succEmb n) = σ.descentTopSet := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false, exists_false,
      zero_notMem_descentTopSet]
  · simp

@[simp]
theorem card_activeDescentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (activeDescentTopSet σ).card = σ.descentCount := by
  rw [← Finset.card_map (Fin.succEmb n), map_succEmb_activeDescentTopSet, σ.card_descentTopSet]

/-- The $0$-$1$ exponent finitely-supported function $\mathbf{1}_S : \sigma \to_0 \mathbb{N}$ of a
finite variable set $S \subseteq \sigma$. -/
noncomputable def finsetExponent {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  S.sum fun i ↦ Finsupp.single i 1

theorem finsetExponent_def {σ : Type*} (S : Finset σ) :
    finsetExponent S = S.sum fun i ↦ Finsupp.single i 1 := by
  rfl

@[simp]
theorem finsetExponent_empty {σ : Type*} : finsetExponent (∅ : Finset σ) = 0 := by
  rfl

@[simp]
theorem finsetExponent_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    finsetExponent S i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [finsetExponent, Finset.sum_insert ha, Finsupp.add_apply, ← finsetExponent_def, ih,
      Finsupp.single_apply]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia, Ne.symm hia]

@[simp]
theorem support_finsetExponent {σ : Type*} (S : Finset σ) :
    (finsetExponent S).support = S := by
  classical
  ext i
  simp [Finsupp.mem_support_iff]

theorem finsetExponent_injective {σ : Type*} :
    Function.Injective (finsetExponent (σ := σ)) := by
  intro S T h
  rw [← support_finsetExponent S, ← support_finsetExponent T, h]

/-- Monomial $\prod_{i \in S} x_i = \mathrm{monomial}(\mathbf{1}_S, 1)$ in `MvPolynomial σ R`. -/
noncomputable def setMonomial (R : Type*) [CommSemiring R] {σ : Type*} (S : Finset σ) :
    MvPolynomial σ R :=
  ∏ i ∈ S, MvPolynomial.X i

theorem setMonomial_def (R : Type*) [CommSemiring R] {σ : Type*} (S : Finset σ) :
    setMonomial R S = ∏ i ∈ S, MvPolynomial.X i := by
  rfl

@[simp]
theorem setMonomial_empty (R : Type*) [CommSemiring R] {σ : Type*} :
    setMonomial R (∅ : Finset σ) = 1 := by
  rfl

theorem setMonomial_eq_monomial (R : Type*) [CommSemiring R] {σ : Type*} (S : Finset σ) :
    setMonomial R S = MvPolynomial.monomial (finsetExponent S) 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp [setMonomial]
  | insert a s ha ih =>
    rw [setMonomial, Finset.prod_insert ha, ← setMonomial_def, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, finsetExponent_def s,
      finsetExponent_def (insert a s), Finset.sum_insert ha]

@[simp]
theorem coeff_setMonomial (R : Type*) [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (S : Finset σ) (d : σ →₀ ℕ) :
    (setMonomial R S).coeff d = if finsetExponent S = d then 1 else 0 := by
  rw [setMonomial_eq_monomial, MvPolynomial.coeff_monomial]

theorem isMultilinear_setMonomial (R : Type*) [CommSemiring R] {σ : Type*} (S : Finset σ) :
    IsMultilinear (setMonomial R S) := by
  classical
  rw [isMultilinear_iff]
  intro m hm i
  rw [MvPolynomial.mem_support_iff, coeff_setMonomial] at hm
  split_ifs at hm with heq
  · subst heq
    by_cases hi : i ∈ S <;> simp [hi]
  · exact absurd rfl hm

/-- The descents-ascents $n$-th Eulerian polynomial
$A_n(\mathbf{x}, \mathbf{y}) = \sum_{\sigma \in \mathfrak{S}_{n+1}}
\prod_{i \in \mathcal{DT}(\sigma)} x_i \prod_{j \in \mathcal{AT}(\sigma)} y_j$, with `Sum.inl`
indexing $\mathbf{x}$ and `Sum.inr` indexing $\mathbf{y}$. -/
noncomputable def eulerianAscentDescentPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) R :=
  ∑ σ : Perm (Fin (n + 1)),
    (∏ i ∈ σ.descentTopSet, MvPolynomial.X (Sum.inl i)) *
      (∏ j ∈ σ.ascentTopSet, MvPolynomial.X (Sum.inr j))

theorem eulerianAscentDescentPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    eulerianAscentDescentPoly R n =
      ∑ σ : Perm (Fin (n + 1)),
        (∏ i ∈ σ.descentTopSet, MvPolynomial.X (Sum.inl i)) *
          (∏ j ∈ σ.ascentTopSet, MvPolynomial.X (Sum.inr j)) := by
  rfl

/-- The $n$-th multivariate descents Eulerian polynomial
$A_n(x_1, \dots, x_{n+1}) = A_n(\mathbf{x}, \mathbf{1}) =
\sum_{\sigma \in \mathfrak{S}_{n+1}} \prod_{i \in \mathcal{DT}(\sigma)} x_i$ in `n + 1` variables
(where `0 : Fin (n + 1)` corresponds to the ghost variable $x_1$). -/
noncomputable def multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R :=
  ∑ σ : Perm (Fin (n + 1)), setMonomial R σ.descentTopSet

theorem multivariateEulerianPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    multivariateEulerianPoly R n =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R σ.descentTopSet := by
  rfl

/-- Setting $y_j = 1$ in $A_n(\mathbf{x}, \mathbf{y})$ yields $A_n(\mathbf{x})$. -/
theorem aeval_inr_one_eulerianAscentDescentPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial (Fin (n + 1)) R)))
      (eulerianAscentDescentPoly R n) = multivariateEulerianPoly R n := by
  simp [eulerianAscentDescentPoly, multivariateEulerianPoly, setMonomial]

/-- The $n$-th multivariate Eulerian polynomial $A_n(x_2, \dots, x_{n+1})$ written in its $n$
strictly appearing variables `Fin n`. -/
noncomputable def activeEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ σ : Perm (Fin (n + 1)), setMonomial R (activeDescentTopSet σ)

theorem activeEulerianPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    activeEulerianPoly R n =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (activeDescentTopSet σ) := by
  rfl

/-- Embedding the active variables `Fin n` via `Fin.succ` recovers
`multivariateEulerianPoly R n` with its ghost variable `0 : Fin (n + 1)`. -/
@[simp]
theorem rename_succ_activeEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial.rename Fin.succ (activeEulerianPoly R n) = multivariateEulerianPoly R n := by
  rw [activeEulerianPoly_def, multivariateEulerianPoly_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← map_succEmb_activeDescentTopSet σ, setMonomial_def, setMonomial_def, map_prod,
    Finset.prod_map]
  simp

/-- Specializing all variables $x_i \mapsto X$ in $A_n(\mathbf{x})$ recovers the univariate
Eulerian polynomial $a_n(X)$. -/
@[simp]
theorem aeval_X_multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial.aeval (fun _ : Fin (n + 1) ↦ (Polynomial.X : R[X]))
      (multivariateEulerianPoly R n) = univariateEulerianPoly R n := by
  simp [multivariateEulerianPoly, univariateEulerianPoly, setMonomial, Perm.card_descentTopSet]

/-- The ghost variable `0 : Fin (n + 1)` ($x_1$) never belongs to
`(multivariateEulerianPoly R n).vars`. -/
@[simp]
theorem zero_notMem_vars_multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (0 : Fin (n + 1)) ∉ (multivariateEulerianPoly R n).vars := by
  rw [← rename_succ_activeEulerianPoly R n]
  intro h0
  obtain ⟨j, _, hj⟩ := MvPolynomial.mem_vars_rename Fin.succ (activeEulerianPoly R n) h0
  exact Fin.succ_ne_zero j hj

/-! ### Section 3 & Section 4: Multivariate reciprocals, monomialmaximality, mirrorpalindromicity -/

/-- A polynomial $A \in R[\mathbf{x}]$ is *strictly* in all variables of a finite index type
$\sigma$ when every variable $i \in \sigma$ strictly appears in $A$ (`A.vars = Finset.univ`). -/
def IsStrictlyInAllVars {σ R : Type*} [Fintype σ] [CommSemiring R]
    (A : MvPolynomial σ R) : Prop :=
  A.vars = Finset.univ

theorem isStrictlyInAllVars_def {σ R : Type*} [Fintype σ] [CommSemiring R]
    (A : MvPolynomial σ R) :
    IsStrictlyInAllVars A = (A.vars = Finset.univ) := by
  rfl

@[simp]
theorem isStrictlyInAllVars_iff {σ R : Type*} [Fintype σ] [CommSemiring R]
    {A : MvPolynomial σ R} :
    IsStrictlyInAllVars A ↔ A.vars = Finset.univ := by
  rfl

/-- Componentwise maximum exponent `A.support.sup id` defining the minimum-degree cofactor monomial
$m_A$ of a multivariate polynomial $A$. -/
noncomputable def cofactorExponent {σ R : Type*} [CommSemiring R]
    (A : MvPolynomial σ R) : σ →₀ ℕ :=
  A.support.sup id

theorem cofactorExponent_def {σ R : Type*} [CommSemiring R] (A : MvPolynomial σ R) :
    cofactorExponent A = A.support.sup id := by
  rfl

@[simp]
theorem cofactorExponent_zero {σ R : Type*} [CommSemiring R] :
    cofactorExponent (0 : MvPolynomial σ R) = 0 := by
  simp [cofactorExponent]
  rfl

theorem le_cofactorExponent_of_mem_support {σ R : Type*} [CommSemiring R]
    {A : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ A.support) :
    d ≤ cofactorExponent A :=
  Finset.le_sup (f := id) hd

@[simp]
theorem cofactorExponent_apply {σ R : Type*} [CommSemiring R]
    (A : MvPolynomial σ R) (i : σ) :
    cofactorExponent A i = A.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, cofactorExponent]
  induction A.support using Finset.induction with
  | empty => rfl
  | insert d t _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finsupp.sup_apply, ih]
    rfl

/-- The minimum-degree monic cofactor monomial $m_A = \mathbf{x}^{\mathrm{cofactorExponent}(A)}$. -/
noncomputable def cofactorMonomial {σ R : Type*} [CommSemiring R]
    (A : MvPolynomial σ R) : MvPolynomial σ R :=
  MvPolynomial.monomial (cofactorExponent A) 1

theorem cofactorMonomial_def {σ R : Type*} [CommSemiring R] (A : MvPolynomial σ R) :
    cofactorMonomial A = MvPolynomial.monomial (cofactorExponent A) 1 := by
  rfl

@[simp]
theorem cofactorMonomial_zero {σ R : Type*} [CommSemiring R] :
    cofactorMonomial (0 : MvPolynomial σ R) = 1 := by
  simp [cofactorMonomial]

/-- The multivariate reciprocal polynomial
$\mathrm{rec}(A)(\mathbf{x}) = m_A A(x_1^{-1}, \dots, x_n^{-1}) =
\sum_{d \in \mathrm{supp}(A)} A_d \mathbf{x}^{\mathrm{cofactorExponent}(A) - d}$. -/
noncomputable def mvReciprocal {σ R : Type*} [CommSemiring R]
    (A : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ A.support, MvPolynomial.monomial (cofactorExponent A - d) (A.coeff d)

theorem mvReciprocal_def {σ R : Type*} [CommSemiring R] (A : MvPolynomial σ R) :
    mvReciprocal A =
      ∑ d ∈ A.support, MvPolynomial.monomial (cofactorExponent A - d) (A.coeff d) := by
  rfl

@[simp]
theorem mvReciprocal_zero {σ R : Type*} [CommSemiring R] :
    mvReciprocal (0 : MvPolynomial σ R) = 0 := by
  simp [mvReciprocal]

@[simp]
theorem coeff_mvReciprocal {σ R : Type*} [CommSemiring R]
    (A : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (mvReciprocal A).coeff m =
      if m ≤ cofactorExponent A then A.coeff (cofactorExponent A - m) else 0 := by
  classical
  rw [mvReciprocal_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hm
  · by_cases hmem : cofactorExponent A - m ∈ A.support
    · rw [Finset.sum_eq_single (cofactorExponent A - m)]
      · have hsub : cofactorExponent A - (cofactorExponent A - m) = m := by
          ext i
          have hmi : m i ≤ A.degreeOf i := by simpa using hm i
          simp only [Finsupp.tsub_apply, cofactorExponent_apply]
          exact Nat.sub_sub_self hmi
        simp [hsub]
      · intro d hd hne
        have hsub : cofactorExponent A - d ≠ m := by
          intro heq
          apply hne
          have hle := le_cofactorExponent_of_mem_support hd
          ext i
          have hi := congr_arg (fun f : σ →₀ ℕ ↦ f i) heq
          have hdi : d i ≤ A.degreeOf i := by simpa using hle i
          simp only [Finsupp.tsub_apply, cofactorExponent_apply] at hi ⊢
          omega
        simp [hsub]
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
      intro d hd
      have hne : cofactorExponent A - d ≠ m := by
        intro heq
        apply hmem
        have hdeq : cofactorExponent A - m = d := by
          have hle := le_cofactorExponent_of_mem_support hd
          ext i
          have hi := congr_arg (fun f : σ →₀ ℕ ↦ f i) heq
          have hdi : d i ≤ A.degreeOf i := by simpa using hle i
          simp only [Finsupp.tsub_apply, cofactorExponent_apply] at hi ⊢
          omega
        rwa [hdeq]
      simp [hne]
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hne : cofactorExponent A - d ≠ m := by
      intro heq
      apply hm
      rw [← heq]
      intro i
      exact Nat.sub_le _ _
    simp [hne]

/-- A multiaffine polynomial $A$ is *monomialmaximal* if the coefficient of the maximal multiaffine
monomial $\prod_{i \in \mathrm{vars}(A)} x_i$ in its strictly appearing variables is nonzero. -/
def IsMonomialMaximal {σ R : Type*} [CommSemiring R] (A : MvPolynomial σ R) : Prop :=
  IsMultilinear A ∧ A.coeff (finsetExponent A.vars) ≠ 0

theorem isMonomialMaximal_def {σ R : Type*} [CommSemiring R] (A : MvPolynomial σ R) :
    IsMonomialMaximal A = (IsMultilinear A ∧ A.coeff (finsetExponent A.vars) ≠ 0) := by
  rfl

@[simp]
theorem isMonomialMaximal_iff {σ R : Type*} [CommSemiring R] {A : MvPolynomial σ R} :
    IsMonomialMaximal A ↔ IsMultilinear A ∧ A.coeff (finsetExponent A.vars) ≠ 0 := by
  rfl

/-- Variable-reversing mirror map $\mathrm{mirror}(x_1, \dots, x_n) = (x_n, \dots, x_1)$ on tuples
indexed by `Fin n`. -/
def mirrorTuple {n : ℕ} {α : Type*} (x : Fin n → α) : Fin n → α :=
  fun i ↦ x i.rev

theorem mirrorTuple_def {n : ℕ} {α : Type*} (x : Fin n → α) :
    mirrorTuple x = fun i ↦ x i.rev := by
  rfl

@[simp]
theorem mirrorTuple_apply {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin n) :
    mirrorTuple x i = x i.rev := by
  rfl

@[simp]
theorem mirrorTuple_mirrorTuple {n : ℕ} {α : Type*} (x : Fin n → α) :
    mirrorTuple (mirrorTuple x) = x := by
  ext i; simp

/-- Conditioned permutation subset $A^{a \to b} = \{\sigma \in A \mid \sigma(a) = b\}$. -/
def conditionedPerms {n : ℕ} (A : Finset (Perm (Fin n))) (a b : Fin n) :
    Finset (Perm (Fin n)) :=
  A.filter fun σ ↦ σ a = b

theorem conditionedPerms_def {n : ℕ} (A : Finset (Perm (Fin n))) (a b : Fin n) :
    conditionedPerms A a b = A.filter fun σ ↦ σ a = b := by
  rfl

@[simp]
theorem mem_conditionedPerms_iff {n : ℕ} (A : Finset (Perm (Fin n))) (a b : Fin n)
    (σ : Perm (Fin n)) :
    σ ∈ conditionedPerms A a b ↔ σ ∈ A ∧ σ a = b :=
  Finset.mem_filter

/-- A polynomial $p \in R[x_1, \dots, x_n]$ is *mirrorpalindromic* if
$\mathrm{rec}(p)(\mathbf{x}) = p(\mathrm{mirror}(\mathbf{x}))$. -/
def IsMirrorPalindromic {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) : Prop :=
  mvReciprocal p = MvPolynomial.rename Fin.rev p

theorem isMirrorPalindromic_def {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    IsMirrorPalindromic p = (mvReciprocal p = MvPolynomial.rename Fin.rev p) := by
  rfl

@[simp]
theorem isMirrorPalindromic_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} :
    IsMirrorPalindromic p ↔ mvReciprocal p = MvPolynomial.rename Fin.rev p := by
  rfl

@[simp]
theorem eval_rename_rev {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) (x : Fin n → R) :
    MvPolynomial.eval x (MvPolynomial.rename Fin.rev p) =
      MvPolynomial.eval (mirrorTuple x) p := by
  rw [MvPolynomial.eval_rename]
  rfl

/-! ### Section 5, Section 7 & Section 8: 1-based top sets, counting operators, and excedances -/

/-- Order-preserving $1$-based shift embedding `Fin m ↪ ℕ` sending `i` to `i.val + 1` in
`[1, m]`. -/
def shiftOneEmb (m : ℕ) : Fin m ↪ ℕ :=
  ⟨fun i ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩

@[simp]
theorem shiftOneEmb_apply (m : ℕ) (i : Fin m) : shiftOneEmb m i = i.val + 1 := by
  rfl

/-- The $1$-indexed descent top set $\mathcal{DT}(\sigma) \subseteq [2, m]$ of
$\sigma \in \mathfrak{S}_m$. -/
def descentTopNatSet {m : ℕ} (σ : Perm (Fin m)) : Finset ℕ :=
  σ.descentTopSet.map (shiftOneEmb m)

theorem descentTopNatSet_def {m : ℕ} (σ : Perm (Fin m)) :
    descentTopNatSet σ = σ.descentTopSet.map (shiftOneEmb m) := by
  rfl

theorem descentTopNatSet_subset_Icc {m : ℕ} (σ : Perm (Fin m)) :
    descentTopNatSet σ ⊆ Finset.Icc 2 m := by
  rcases m with _ | n
  · simp [descentTopNatSet]
  · intro x hx
    simp only [descentTopNatSet, Finset.mem_map, shiftOneEmb_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi0 : i ≠ 0 := fun h ↦ zero_notMem_descentTopSet σ (h ▸ hi)
    have hpos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩

/-- Exact descent-top set $R(n, S) = \{\sigma \in \mathfrak{S}_{n+1} \mid
S = \mathcal{DT}(\sigma)\}$. -/
def exactDescentSet (n : ℕ) (S : Finset ℕ) : Finset (Perm (Fin (n + 1))) :=
  Finset.univ.filter fun σ ↦ descentTopNatSet σ = S

theorem exactDescentSet_def (n : ℕ) (S : Finset ℕ) :
    exactDescentSet n S = Finset.univ.filter fun σ ↦ descentTopNatSet σ = S := by
  rfl

@[simp]
theorem mem_exactDescentSet_iff (n : ℕ) (S : Finset ℕ) (σ : Perm (Fin (n + 1))) :
    σ ∈ exactDescentSet n S ↔ descentTopNatSet σ = S := by
  simp [exactDescentSet]

/-- Contained descent-top set $X(\mathfrak{S}_m) = \{\sigma \in \mathfrak{S}_m \mid
\mathcal{DT}(\sigma) \subseteq X\}$. -/
def subsetDescentSet (m : ℕ) (X : Finset ℕ) : Finset (Perm (Fin m)) :=
  Finset.univ.filter fun σ ↦ descentTopNatSet σ ⊆ X

theorem subsetDescentSet_def (m : ℕ) (X : Finset ℕ) :
    subsetDescentSet m X = Finset.univ.filter fun σ ↦ descentTopNatSet σ ⊆ X := by
  rfl

@[simp]
theorem mem_subsetDescentSet_iff (m : ℕ) (X : Finset ℕ) (σ : Perm (Fin m)) :
    σ ∈ subsetDescentSet m X ↔ descentTopNatSet σ ⊆ X := by
  simp [subsetDescentSet]

/-- Auxiliary consecutive-gap builder for `alphaOp`. -/
def alphaAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, x :: xs => (x - prev) :: alphaAux x xs

@[simp]
theorem alphaAux_nil (prev : ℕ) : alphaAux prev [] = [] := by
  rfl

@[simp]
theorem alphaAux_cons (prev x : ℕ) (xs : List ℕ) :
    alphaAux prev (x :: xs) = (x - prev) :: alphaAux x xs := by
  rfl

/-- Consecutive-difference operator $\alpha(X) = (x_1 - 1, x_2 - x_1, \dots, x_k - x_{k-1})$ for
an ordered finite set $X = \{x_1 < \dots < x_k\} \subseteq \mathbb{N}$, with
$\alpha(\emptyset) = ()$. -/
def alphaOp (X : Finset ℕ) : List ℕ :=
  alphaAux 1 (X.sort (· ≤ ·))

theorem alphaOp_def (X : Finset ℕ) : alphaOp X = alphaAux 1 (X.sort (· ≤ ·)) := by
  rfl

@[simp]
theorem alphaOp_empty : alphaOp ∅ = [] := by
  simp [alphaOp]

/-- Tuple exponential-factorial operator
$(\beta_1, \dots, \beta_k)\hat{!} =
(k + 1)^{\beta_1} k^{\beta_2} \cdots 3^{\beta_{k-1}} 2^{\beta_k}$, with $()\hat{!} = 1$. -/
def hatFactorial : List ℕ → ℕ
  | [] => 1
  | b :: bs => (bs.length + 2) ^ b * hatFactorial bs

@[simp]
theorem hatFactorial_nil : hatFactorial [] = 1 := by
  rfl

@[simp]
theorem hatFactorial_cons (b : ℕ) (bs : List ℕ) :
    hatFactorial (b :: bs) = (bs.length + 2) ^ b * hatFactorial bs := by
  rfl

/-- Order-reversing reflection $\tau_s(i) = s + 3 - i$ on $[1, s + 2]$ (inducing a permutation of
$[2, s + 1]$). -/
def tauMap (s i : ℕ) : ℕ :=
  s + 3 - i

@[simp]
theorem tauMap_apply (s i : ℕ) : tauMap s i = s + 3 - i := by
  rfl

/-- Image $\tau_s(S) = \{\tau_s(i) \mid i \in S\}$ of a finite subset $S \subseteq \mathbb{N}$. -/
def tauSet (s : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (tauMap s)

theorem tauSet_def (s : ℕ) (S : Finset ℕ) : tauSet s S = S.image (tauMap s) := by
  rfl

/-- Upper-augmented subset $W^{\max} = W \cup \{n + 2\}$. -/
def withMaxElem (n : ℕ) (W : Finset ℕ) : Finset ℕ :=
  insert (n + 2) W

@[simp]
theorem withMaxElem_def (n : ℕ) (W : Finset ℕ) : withMaxElem n W = insert (n + 2) W := by
  rfl

/-- Lower-augmented subset $W^{\min} = W \cup \{1\}$. -/
def withMinElem (W : Finset ℕ) : Finset ℕ :=
  insert 1 W

@[simp]
theorem withMinElem_def (W : Finset ℕ) : withMinElem W = insert 1 W := by
  rfl

/-- Excedance value (top) set $\{\sigma(i) \mid i < \sigma(i)\}$ of $\sigma \in \mathfrak{S}_m$. -/
def excedanceTopSet {m : ℕ} (σ : Perm (Fin m)) : Finset (Fin m) :=
  σ.excedanceSet.image σ

theorem excedanceTopSet_def {m : ℕ} (σ : Perm (Fin m)) :
    excedanceTopSet σ = σ.excedanceSet.image σ := by
  rfl

@[simp]
theorem mem_excedanceTopSet_iff {m : ℕ} (σ : Perm (Fin m)) (v : Fin m) :
    v ∈ excedanceTopSet σ ↔ ∃ i : Fin m, i < σ i ∧ σ i = v := by
  simp [excedanceTopSet, Perm.mem_excedanceSet_iff]

/-- The $1$-indexed excedance top set $\mathrm{exc}(\sigma) =
\{\sigma(i) \in [m] \mid \sigma(i) > i\} \subseteq [2, m]$. -/
def excedanceTopNatSet {m : ℕ} (σ : Perm (Fin m)) : Finset ℕ :=
  (excedanceTopSet σ).map (shiftOneEmb m)

theorem excedanceTopNatSet_def {m : ℕ} (σ : Perm (Fin m)) :
    excedanceTopNatSet σ = (excedanceTopSet σ).map (shiftOneEmb m) := by
  rfl

/-- Exact excedance-top set $r(n, X) = \{\sigma \in \mathfrak{S}_{n+1} \mid
\mathrm{exc}(\sigma) = X\}$. -/
def exactExcedanceSet (n : ℕ) (X : Finset ℕ) : Finset (Perm (Fin (n + 1))) :=
  Finset.univ.filter fun σ ↦ excedanceTopNatSet σ = X

theorem exactExcedanceSet_def (n : ℕ) (X : Finset ℕ) :
    exactExcedanceSet n X = Finset.univ.filter fun σ ↦ excedanceTopNatSet σ = X := by
  rfl

@[simp]
theorem mem_exactExcedanceSet_iff (n : ℕ) (X : Finset ℕ) (σ : Perm (Fin (n + 1))) :
    σ ∈ exactExcedanceSet n X ↔ excedanceTopNatSet σ = X := by
  simp [exactExcedanceSet]

/-! ### Section 9: Completeness and degree-completeness of multiaffine polynomials -/

/-- A multiaffine polynomial $p$ in a variable set $\sigma$ is *complete* if every possible
multiaffine monomial $\prod_{i \in S} x_i$ ($S \subseteq \sigma$) has a nonzero coefficient in
$p$. -/
def IsCompleteMultiaffine {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) : Prop :=
  IsMultilinear p ∧ ∀ S : Finset σ, p.coeff (finsetExponent S) ≠ 0

theorem isCompleteMultiaffine_def {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) :
    IsCompleteMultiaffine p =
      (IsMultilinear p ∧ ∀ S : Finset σ, p.coeff (finsetExponent S) ≠ 0) := by
  rfl

@[simp]
theorem isCompleteMultiaffine_iff {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} :
    IsCompleteMultiaffine p ↔
      IsMultilinear p ∧ ∀ S : Finset σ, p.coeff (finsetExponent S) ≠ 0 := by
  rfl

/-- A multiaffine polynomial strictly in $n = |\sigma|$ variables is *degree-complete* if every
total degree $k \in \{1, \dots, |\sigma|\}$ appears with nonzero coefficient at least once. -/
def IsDegreeCompleteMultiaffine {σ R : Type*} [Fintype σ] [CommSemiring R]
    (p : MvPolynomial σ R) : Prop :=
  IsMultilinear p ∧ IsStrictlyInAllVars p ∧
    ∀ k ∈ Finset.Icc 1 (Fintype.card σ), ∃ d ∈ p.support, (d.sum fun _ e ↦ e) = k

theorem isDegreeCompleteMultiaffine_def {σ R : Type*} [Fintype σ] [CommSemiring R]
    (p : MvPolynomial σ R) :
    IsDegreeCompleteMultiaffine p =
      (IsMultilinear p ∧ IsStrictlyInAllVars p ∧
        ∀ k ∈ Finset.Icc 1 (Fintype.card σ), ∃ d ∈ p.support, (d.sum fun _ e ↦ e) = k) := by
  rfl

@[simp]
theorem isDegreeCompleteMultiaffine_iff {σ R : Type*} [Fintype σ] [CommSemiring R]
    {p : MvPolynomial σ R} :
    IsDegreeCompleteMultiaffine p ↔
      IsMultilinear p ∧ IsStrictlyInAllVars p ∧
        ∀ k ∈ Finset.Icc 1 (Fintype.card σ), ∃ d ∈ p.support, (d.sum fun _ e ↦ e) = k := by
  rfl

end Papers.arxiv_2601_15527
