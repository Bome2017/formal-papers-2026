module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Foundations for Adaptive Local Kernel Methods (`arXiv:2607.14057`, Section 2)

This module formalizes multi-index notation, multi-index dimension $M_{d,m}$, graded lexicographic
ordering, multi-index partial derivatives $\partial^{\boldsymbol{\alpha}}$, and linear
differential operators $\mathcal{L}$ (including Laplace, Dirichlet, and Neumann operators) for
*"Adaptivity in Local Kernel Based Methods for Approximating Solutions to the Poisson Equation"*
(`arXiv:2607.14057v1`).

## Main declarations

* `Papers.arxiv_2607_14057.multiIndexOrder`, `multiIndexFactorial`, `multiIndexCount`:
  multi-index order, factorial, and polynomial space dimension $M_{d,m} = \binom{m+d}{m}$.
* `Papers.arxiv_2607_14057.multiIndexCount_product_counterexample`,
  `card_principalLattice_eq_factorial_div`: counterexample and sharp repair for the missing
  division in $M_{d,m}$ (`main.tex:232`).
* `Papers.arxiv_2607_14057.gradedMultiIndexEquiv`: degree-graded lexicographic enumeration of
  all multi-indices of order $\le m$.
* `Papers.arxiv_2607_14057.partialDeriv`, `linearDiffOp`, `laplaceCoeff`, `dirichletCoeff`,
  `neumannCoeff`: multi-index differential operator $\mathcal{L}$ and its Laplace, Dirichlet, and
  Neumann specializations.

## Source correspondence

* `main.tex` (`\label{sec:MathDescription}`, L222–260):
  `multiIndexOrder`, `multiIndexFactorial`, `multiIndexCount`, `gradedMultiIndexEquiv`,
  `partialDeriv`, `linearDiffOp`, `laplaceCoeff`, `dirichletCoeff`, `neumannCoeff`.

## Formalization notes

* `main.tex:232` (`arXiv:2607.14057v1`): writes $M_{d,m} \vcentcolon= ((m+d)!)(m!d!)$, omitting
  division. Counterexampled for $d = 2, m = 1$ in `multiIndexCount_product_counterexample`
  ($12 \ne 3$); sharply repaired in `card_principalLattice_eq_factorial_div`.
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric Laplacian
open scoped RealInnerProductSpace Topology ContDiff

/-! ### 1. Multi-Indices, Dimension Formula, and Graded Lexicographic Ordering -/

section MultiIndex

/-- Total order $|\boldsymbol{\alpha}| = \sum_{j=1}^d [\boldsymbol{\alpha}]_j$ of a multi-index
`α : Fin d → ℕ`. -/
def multiIndexOrder {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, α j

/-- Definitional formula for `multiIndexOrder`. -/
theorem multiIndexOrder_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexOrder α = ∑ j : Fin d, α j := by rfl

@[simp, grind =]
theorem multiIndexOrder_zero (d : ℕ) : multiIndexOrder (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexOrder_def]

@[simp, grind =]
theorem multiIndexOrder_single {d : ℕ} (j : Fin d) (k : ℕ) :
    multiIndexOrder (Pi.single j k) = k := by
  simp [multiIndexOrder_def]

@[simp, grind =]
theorem multiIndexOrder_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexOrder (α + β) = multiIndexOrder α + multiIndexOrder β := by
  simp [multiIndexOrder_def, Finset.sum_add_distrib]

/-- Multi-index factorial $\boldsymbol{\alpha}! = \prod_{j=1}^d ([\boldsymbol{\alpha}]_j)!$. -/
def multiIndexFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∏ j : Fin d, (α j).factorial

/-- Definitional formula for `multiIndexFactorial`. -/
theorem multiIndexFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFactorial α = ∏ j : Fin d, (α j).factorial := by rfl

/-- Every multi-index factorial is strictly positive. -/
theorem multiIndexFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexFactorial α := by
  rw [multiIndexFactorial_def]
  exact Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)

@[simp, grind =]
theorem multiIndexFactorial_zero (d : ℕ) : multiIndexFactorial (0 : Fin d → ℕ) = 1 := by
  simp [multiIndexFactorial_def]

/-- Dimension $M_{d,m} = \binom{m + d}{m}$ of the space of $d$-variate polynomials of total degree
at most $m$. -/
def multiIndexCount (d m : ℕ) : ℕ :=
  (m + d).choose m

/-- Definitional formula for `multiIndexCount`. -/
theorem multiIndexCount_def (d m : ℕ) :
    multiIndexCount d m = (m + d).choose m := by rfl

/-- `multiIndexCount d m` equals the cardinality of `MvPolynomial.PrincipalLattice d m`. -/
theorem multiIndexCount_eq_card_principalLattice (d m : ℕ) :
    multiIndexCount d m = Fintype.card (MvPolynomial.PrincipalLattice d m) := by
  rw [multiIndexCount_def, MvPolynomial.card_principalLattice, Nat.add_comm]

/-- **Source typographical note (`main.tex:232`, `arXiv:2607.14057v1`)**: the literal product
formula $((m+d)!)(m!d!)$ does not equal the cardinality of
$\{\boldsymbol{\alpha} \in \mathbb{N}^d : |\boldsymbol{\alpha}| \le m\}$, e.g., at $d = 2, m = 1$
($12 \ne 3$). -/
theorem multiIndexCount_product_counterexample :
    (Nat.factorial (1 + 2)) * (Nat.factorial 1 * Nat.factorial 2) ≠
      Fintype.card (MvPolynomial.PrincipalLattice 2 1) := by
  rw [MvPolynomial.card_principalLattice]
  decide

/-- Repaired multi-index count formula (`main.tex:232`):
$\binom{m+d}{m} = \frac{(m+d)!}{m!\,d!}$. -/
theorem card_principalLattice_eq_factorial_div (d m : ℕ) :
    Fintype.card (MvPolynomial.PrincipalLattice d m) =
      (m + d).factorial / (m.factorial * d.factorial) := by
  rw [MvPolynomial.card_principalLattice, Nat.add_comm d m,
    Nat.choose_eq_factorial_div_factorial (Nat.le_add_right m d), Nat.add_sub_cancel_left]

/-- Strict lexicographic comparison on multi-indices `f g : Fin d → ℕ`. -/
def coordLexLt {d : ℕ} (f g : Fin d → ℕ) : Prop :=
  ∃ j : Fin d, (∀ i < j, f i = g i) ∧ f j < g j

/-- Definitional characterization of `coordLexLt`. -/
theorem coordLexLt_iff {d : ℕ} (f g : Fin d → ℕ) :
    coordLexLt f g ↔ ∃ j : Fin d, (∀ i < j, f i = g i) ∧ f j < g j := Iff.rfl

private instance instDecidableCoordLexLt {d : ℕ} (f g : Fin d → ℕ) :
    Decidable (coordLexLt f g) :=
  inferInstanceAs (Decidable (∃ j : Fin d, (∀ i < j, f i = g i) ∧ f j < g j))

private lemma coordLexLt_asymm {d : ℕ} {f g : Fin d → ℕ}
    (h1 : coordLexLt f g) (h2 : coordLexLt g f) : False := by
  rcases h1 with ⟨j₁, hj₁, hlt₁⟩
  rcases h2 with ⟨j₂, hj₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · have := hj₂ j₁ h; omega
  · omega
  · have := hj₁ j₂ h; omega

private lemma coordLexLt_trans {d : ℕ} {f g h : Fin d → ℕ}
    (h1 : coordLexLt f g) (h2 : coordLexLt g h) : coordLexLt f h := by
  rcases h1 with ⟨j₁, hj₁, hlt₁⟩
  rcases h2 with ⟨j₂, hj₂, hlt₂⟩
  rcases le_total j₁ j₂ with hle | hle
  · refine ⟨j₁, fun i hi ↦ (hj₁ i hi).trans (hj₂ i (lt_of_lt_of_le hi hle)), ?_⟩
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [← hj₂ j₁ hlt]; exact hlt₁
    · exact lt_trans hlt₁ hlt₂
  · refine ⟨j₂, fun i hi ↦ (hj₁ i (lt_of_lt_of_le hi hle)).trans (hj₂ i hi), ?_⟩
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [hj₁ j₂ hlt]; exact hlt₂
    · exact lt_trans hlt₁ hlt₂

private lemma coordLexLt_trichotomy {d : ℕ} (f g : Fin d → ℕ) :
    f = g ∨ coordLexLt f g ∨ coordLexLt g f := by
  classical
  by_cases heq : f = g
  · exact Or.inl heq
  · let D : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ f i ≠ g i
    have hD : D.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply heq
      ext i
      by_contra hne
      have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hem] at hi
      exact Finset.notMem_empty i hi
    let j : Fin d := D.min' hD
    have hj_ne : f j ≠ g j := (Finset.mem_filter.mp (D.min'_mem hD)).2
    have hj_min : ∀ i < j, f i = g i := fun i hi ↦ by
      by_contra hne
      have hmem : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact Nat.not_le_of_lt hi (D.min'_le i hmem)
    rcases lt_or_gt_of_ne hj_ne with hlt | hlt
    · exact Or.inr (Or.inl ⟨j, hj_min, hlt⟩)
    · exact Or.inr (Or.inr ⟨j, fun i hi ↦ (hj_min i hi).symm, hlt⟩)

/-- Degree-graded lexicographic preorder relation `gradedMultiIndexLe d m a b` on
`MvPolynomial.PrincipalLattice d m`: lower total order comes first, with ties broken
lexicographically. -/
def gradedMultiIndexLe (d m : ℕ) (a b : MvPolynomial.PrincipalLattice d m) : Prop :=
  multiIndexOrder a.1 < multiIndexOrder b.1 ∨
    (multiIndexOrder a.1 = multiIndexOrder b.1 ∧ (a.1 = b.1 ∨ coordLexLt a.1 b.1))

/-- Definitional characterization of `gradedMultiIndexLe`. -/
theorem gradedMultiIndexLe_iff (d m : ℕ) (a b : MvPolynomial.PrincipalLattice d m) :
    gradedMultiIndexLe d m a b ↔
      multiIndexOrder a.1 < multiIndexOrder b.1 ∨
        (multiIndexOrder a.1 = multiIndexOrder b.1 ∧ (a.1 = b.1 ∨ coordLexLt a.1 b.1)) :=
  Iff.rfl

private instance instDecidableGradedMultiIndexLe (d m : ℕ) :
    DecidableRel (gradedMultiIndexLe d m) :=
  fun a b ↦ inferInstanceAs (Decidable (multiIndexOrder a.1 < multiIndexOrder b.1 ∨
    (multiIndexOrder a.1 = multiIndexOrder b.1 ∧ (a.1 = b.1 ∨ coordLexLt a.1 b.1))))

private lemma gradedMultiIndexLe_trans (d m : ℕ) :
    IsTrans (MvPolynomial.PrincipalLattice d m) (gradedMultiIndexLe d m) where
  trans a b c hab hbc := by
    rcases hab with ha | ⟨hea, heq1 | hca⟩
    · rcases hbc with hb | ⟨heb, _⟩
      · exact Or.inl (lt_trans ha hb)
      · exact Or.inl (heb ▸ ha)
    · rcases hbc with hb | ⟨heb, hcb⟩
      · exact Or.inl (hea.symm ▸ hb)
      · exact Or.inr ⟨hea.trans heb, by rw [heq1]; exact hcb⟩
    · rcases hbc with hb | ⟨heb, heq2 | hcb⟩
      · exact Or.inl (hea.symm ▸ hb)
      · exact Or.inr ⟨hea.trans heb, Or.inr (heq2 ▸ hca)⟩
      · exact Or.inr ⟨hea.trans heb, Or.inr (coordLexLt_trans hca hcb)⟩

private lemma gradedMultiIndexLe_antisymm (d m : ℕ) :
    Std.Antisymm (gradedMultiIndexLe d m) where
  antisymm a b hab hba := by
    rcases hab with ha | ⟨hea, heq | hca⟩
    · rcases hba with hb | ⟨heb, _⟩ <;> omega
    · exact Subtype.ext heq
    · rcases hba with hb | ⟨heb, heq | hcb⟩
      · omega
      · exact Subtype.ext heq.symm
      · exact absurd hca (fun h ↦ coordLexLt_asymm h hcb)

private lemma gradedMultiIndexLe_total (d m : ℕ) :
    Std.Total (gradedMultiIndexLe d m) where
  total a b := by
    rcases lt_trichotomy (multiIndexOrder a.1) (multiIndexOrder b.1) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases coordLexLt_trichotomy a.1 b.1 with hab | hlt | hgt
      · exact Or.inl (Or.inr ⟨heq, Or.inl hab⟩)
      · exact Or.inl (Or.inr ⟨heq, Or.inr hlt⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr hgt⟩)
    · exact Or.inr (Or.inl hgt)

private noncomputable def gradedMultiIndexList (d m : ℕ) :
    List (MvPolynomial.PrincipalLattice d m) :=
  let _ := instDecidableGradedMultiIndexLe d m
  let _ := gradedMultiIndexLe_trans d m
  let _ := gradedMultiIndexLe_antisymm d m
  let _ := gradedMultiIndexLe_total d m
  (Finset.univ : Finset (MvPolynomial.PrincipalLattice d m)).sort (gradedMultiIndexLe d m)

private lemma gradedMultiIndexList_length (d m : ℕ) :
    (gradedMultiIndexList d m).length = multiIndexCount d m := by
  classical
  let _ := instDecidableGradedMultiIndexLe d m
  let _ := gradedMultiIndexLe_trans d m
  let _ := gradedMultiIndexLe_antisymm d m
  let _ := gradedMultiIndexLe_total d m
  change ((Finset.univ : Finset (MvPolynomial.PrincipalLattice d m)).sort
    (gradedMultiIndexLe d m)).length = multiIndexCount d m
  rw [Finset.length_sort, Finset.card_univ, multiIndexCount_eq_card_principalLattice]

/-- Degree-graded lexicographic equivalence `Fin (multiIndexCount d m) ≃
MvPolynomial.PrincipalLattice d m` enumerating $\{\boldsymbol{\alpha}_l\}_{l=1}^{M_{d,m}}$
(`main.tex:240`). -/
noncomputable def gradedMultiIndexEquiv (d m : ℕ) :
    Fin (multiIndexCount d m) ≃ MvPolynomial.PrincipalLattice d m :=
  have hlen : (gradedMultiIndexList d m).length = multiIndexCount d m :=
    gradedMultiIndexList_length d m
  have hnodup : (gradedMultiIndexList d m).Nodup := by
    classical
    let _ := instDecidableGradedMultiIndexLe d m
    let _ := gradedMultiIndexLe_trans d m
    let _ := gradedMultiIndexLe_antisymm d m
    let _ := gradedMultiIndexLe_total d m
    exact Finset.sort_nodup (Finset.univ : Finset (MvPolynomial.PrincipalLattice d m))
      (gradedMultiIndexLe d m)
  have hmem : ∀ α : MvPolynomial.PrincipalLattice d m, α ∈ gradedMultiIndexList d m := fun α ↦ by
    classical
    let _ := instDecidableGradedMultiIndexLe d m
    let _ := gradedMultiIndexLe_trans d m
    let _ := gradedMultiIndexLe_antisymm d m
    let _ := gradedMultiIndexLe_total d m
    change α ∈ (Finset.univ : Finset (MvPolynomial.PrincipalLattice d m)).sort
      (gradedMultiIndexLe d m)
    rw [Finset.mem_sort]
    exact Finset.mem_univ α
  { toFun := fun i ↦ (gradedMultiIndexList d m)[i.1]'(by rw [hlen]; exact i.2)
    invFun := fun α ↦ ⟨(gradedMultiIndexList d m).idxOf α,
      hlen ▸ List.idxOf_lt_length_of_mem (hmem α)⟩
    left_inv := fun i ↦ Fin.ext (hnodup.idxOf_getElem i.1 (by omega))
    right_inv := fun α ↦ List.getElem_idxOf _ }

/-- Order monotonicity along `gradedMultiIndexEquiv`: if `l' ≤ l` then
$|\boldsymbol{\alpha}_{l'}| \le |\boldsymbol{\alpha}_l|$. -/
theorem gradedMultiIndexEquiv_monotone_order (d m : ℕ) {l' l : Fin (multiIndexCount d m)}
    (hle : l' ≤ l) :
    multiIndexOrder (gradedMultiIndexEquiv d m l').1 ≤
      multiIndexOrder (gradedMultiIndexEquiv d m l).1 := by
  classical
  have hpair : (gradedMultiIndexList d m).Pairwise (gradedMultiIndexLe d m) := by
    let _ := instDecidableGradedMultiIndexLe d m
    let _ := gradedMultiIndexLe_trans d m
    let _ := gradedMultiIndexLe_antisymm d m
    let _ := gradedMultiIndexLe_total d m
    exact Finset.pairwise_sort Finset.univ (gradedMultiIndexLe d m)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hrel := List.pairwise_iff_getElem.mp hpair l'.1 l.1
      ((gradedMultiIndexList_length d m).symm ▸ l'.2)
      ((gradedMultiIndexList_length d m).symm ▸ l.2) hlt
    change gradedMultiIndexLe d m (gradedMultiIndexEquiv d m l') (gradedMultiIndexEquiv d m l)
      at hrel
    rcases hrel with ho | ⟨heq, _⟩
    · exact ho.le
    · exact heq.le

/-- Tie-breaking along `gradedMultiIndexEquiv`: if `l' < l` and
$|\boldsymbol{\alpha}_{l'}| = |\boldsymbol{\alpha}_l|$, then $\boldsymbol{\alpha}_{l'}$ strictly
precedes $\boldsymbol{\alpha}_l$ lexicographically. -/
theorem gradedMultiIndexEquiv_lex_of_order_eq (d m : ℕ) {l' l : Fin (multiIndexCount d m)}
    (hlt : l' < l)
    (heq : multiIndexOrder (gradedMultiIndexEquiv d m l').1 =
      multiIndexOrder (gradedMultiIndexEquiv d m l).1) :
    coordLexLt (gradedMultiIndexEquiv d m l').1 (gradedMultiIndexEquiv d m l).1 := by
  classical
  have hpair : (gradedMultiIndexList d m).Pairwise (gradedMultiIndexLe d m) := by
    let _ := instDecidableGradedMultiIndexLe d m
    let _ := gradedMultiIndexLe_trans d m
    let _ := gradedMultiIndexLe_antisymm d m
    let _ := gradedMultiIndexLe_total d m
    exact Finset.pairwise_sort Finset.univ (gradedMultiIndexLe d m)
  have hrel := List.pairwise_iff_getElem.mp hpair l'.1 l.1
    ((gradedMultiIndexList_length d m).symm ▸ l'.2)
    ((gradedMultiIndexList_length d m).symm ▸ l.2) hlt
  change gradedMultiIndexLe d m (gradedMultiIndexEquiv d m l') (gradedMultiIndexEquiv d m l)
    at hrel
  rcases hrel with ho | ⟨_, hsame | hlex⟩
  · omega
  · have heqv : gradedMultiIndexEquiv d m l' = gradedMultiIndexEquiv d m l := Subtype.ext hsame
    exact absurd ((gradedMultiIndexEquiv d m).injective heqv) (ne_of_lt hlt)
  · exact hlex

end MultiIndex

/-! ### 2. Multi-Index Partial Derivatives and Linear Differential Operators -/

section DiffOp

/-- Multi-index partial derivative
$(\partial^{\boldsymbol{\alpha}} u)(\mathbf{x}) =
\left(\prod_{j=1}^d
\frac{\partial^{\alpha_j}}{\partial [\mathbf{x}]_j^{\alpha_j}} u\right)(\mathbf{x})$
evaluated via the canonical coordinate word of `α` on `iteratedFDeriv`. -/
noncomputable def partialDeriv {d : ℕ} (α : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ (∑ j : Fin d, α j) u x
    (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord ⟨α, rfl⟩ r) (1 : ℝ))

/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def {d : ℕ} (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α u x =
      iteratedFDeriv ℝ (∑ j : Fin d, α j) u x
        (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord ⟨α, rfl⟩ r) (1 : ℝ)) := by
  rfl

private lemma iteratedFDeriv_apply_of_eq_zero {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} (hn : n = 0)
    (f : E → G) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x v = f x := by
  subst hn
  simp

private lemma iteratedFDeriv_apply_of_eq_one {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} (hn : n = 1)
    (f : E → G) (x : E) (v : Fin n → E) (w : E) (hw : ∀ r, v r = w) :
    iteratedFDeriv ℝ n f x v = fderiv ℝ f x w := by
  subst hn
  simp [iteratedFDeriv_one_apply, hw 0]

private lemma iteratedFDeriv_apply_of_eq_two {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} (hn : n = 2)
    (f : E → G) (x : E) (v : Fin n → E) (w : E) (hw : ∀ r, v r = w) :
    iteratedFDeriv ℝ n f x v = iteratedFDeriv ℝ 2 f x ![w, w] := by
  subst hn
  congr 1
  ext r
  fin_cases r <;> exact hw _

@[simp, grind =]
theorem partialDeriv_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (0 : Fin d → ℕ) u x = u x := by
  rw [partialDeriv_def]
  exact iteratedFDeriv_apply_of_eq_zero (by simp) u x _

/-- First-order coordinate partial derivative $\partial^{\mathbf{e}_j} u(x) = D u(x)(e_j)$. -/
theorem partialDeriv_single {d : ℕ} (j : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Pi.single j 1) u x = fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [partialDeriv_def]
  have hord : (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i) = 1 := by simp
  have hw : ∀ r : Fin (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i),
      EuclideanSpace.single (RadialBasis.multiIndexWord ⟨Pi.single j 1, rfl⟩ r) (1 : ℝ) =
        EuclideanSpace.single j (1 : ℝ) := fun r ↦ by
    congr 1
    have hcard := RadialBasis.card_filter_multiIndexWord_eq
      (⟨Pi.single j 1, rfl⟩ :
        RadialBasis.MultiIndex d (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i)) j
    have hpi : (Pi.single j (1 : ℕ) : Fin d → ℕ) j = 1 := Pi.single_eq_same j 1
    change (Finset.univ.filter fun s ↦
      RadialBasis.multiIndexWord ⟨Pi.single j 1, rfl⟩ s = j).card =
      (Pi.single j (1 : ℕ) : Fin d → ℕ) j at hcard
    rw [hpi] at hcard
    have hfilt : (Finset.univ.filter fun s ↦
        RadialBasis.multiIndexWord ⟨Pi.single j 1, rfl⟩ s = j).Nonempty :=
      Finset.card_pos.mp (by rw [hcard]; exact Nat.one_pos)
    obtain ⟨s, hs⟩ := hfilt
    have hsub : Subsingleton (Fin (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simp [hord])
    rw [Subsingleton.elim r s]
    exact (Finset.mem_filter.mp hs).2
  exact iteratedFDeriv_apply_of_eq_one hord u x _ (EuclideanSpace.single j (1 : ℝ)) hw

/-- Additivity of `partialDeriv α` at `x` when `u` and `v` are $C^{|\alpha|}$ at `x`. -/
theorem partialDeriv_add {d : ℕ} (α : Fin d → ℕ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ (multiIndexOrder α) u x) (hv : ContDiffAt ℝ (multiIndexOrder α) v x) :
    partialDeriv α (fun z ↦ u z + v z) x = partialDeriv α u x + partialDeriv α v x := by
  rw [multiIndexOrder_def] at hu hv
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have hfun : (fun z ↦ u z + v z) = u + v := rfl
  rw [hfun, iteratedFDeriv_add_apply hu hv]
  rfl

/-- Homogeneity of `partialDeriv α` at `x` for scalar multiples under $C^{|\alpha|}$
regularity. -/
theorem partialDeriv_smul {d : ℕ} (α : Fin d → ℕ) (a : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ (multiIndexOrder α) u x) :
    partialDeriv α (fun z ↦ a * u z) x = a * partialDeriv α u x := by
  rw [multiIndexOrder_def] at hu
  rw [partialDeriv_def, partialDeriv_def]
  rw [show (fun z ↦ a * u z) = fun z ↦ a • u z from rfl, iteratedFDeriv_const_smul_apply' hu]
  rfl

/-- Finite-sum linearity of `partialDeriv α` at `x` under $C^{|\alpha|}$ regularity. -/
theorem partialDeriv_finset_sum {d : ℕ} (α : Fin d → ℕ) {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i ∈ s, ContDiffAt ℝ (multiIndexOrder α) (g i) x) :
    partialDeriv α (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, partialDeriv α (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, partialDeriv_def]
    simp only [Finset.sum_empty]
    have hc : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = Function.const _ (0 : ℝ) := rfl
    rw [hc]
    simp
  | @insert a s ha ih =>
    have hga : ContDiffAt ℝ (multiIndexOrder α) (g a) x := hg a (Finset.mem_insert_self a s)
    have hgs : ContDiffAt ℝ (multiIndexOrder α) (fun z ↦ ∑ i ∈ s, g i z) x :=
      ContDiffAt.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, g i z) = fun z ↦ g a z + ∑ i ∈ s, g i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, partialDeriv_add α hga hgs, Finset.sum_insert ha,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma partialDeriv_two_single_eq {d : ℕ} (j : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Pi.single j 2) u x =
      iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  rw [partialDeriv_def]
  have hord : (∑ i : Fin d, (Pi.single j 2 : Fin d → ℕ) i) = 2 := by simp
  have hw : ∀ r : Fin (∑ i : Fin d, (Pi.single j 2 : Fin d → ℕ) i),
      EuclideanSpace.single (RadialBasis.multiIndexWord ⟨Pi.single j 2, rfl⟩ r) (1 : ℝ) =
        EuclideanSpace.single j (1 : ℝ) := fun r ↦ by
    congr 1
    have hcard := RadialBasis.card_filter_multiIndexWord_eq
      (⟨Pi.single j 2, rfl⟩ :
        RadialBasis.MultiIndex d (∑ i : Fin d, (Pi.single j 2 : Fin d → ℕ) i)) j
    have hpi : (Pi.single j (2 : ℕ) : Fin d → ℕ) j = 2 := Pi.single_eq_same j 2
    change (Finset.univ.filter fun s ↦
      RadialBasis.multiIndexWord ⟨Pi.single j 2, rfl⟩ s = j).card =
      (Pi.single j (2 : ℕ) : Fin d → ℕ) j at hcard
    rw [hpi] at hcard
    have hfilt : (Finset.univ.filter fun s ↦
        RadialBasis.multiIndexWord ⟨Pi.single j 2, rfl⟩ s = j) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard, Fintype.card_fin, hord]
    have hr : r ∈ Finset.univ.filter fun s ↦
        RadialBasis.multiIndexWord ⟨Pi.single j 2, rfl⟩ s = j := by
      rw [hfilt]; exact Finset.mem_univ r
    exact (Finset.mem_filter.mp hr).2
  exact iteratedFDeriv_apply_of_eq_two hord u x _ (EuclideanSpace.single j (1 : ℝ)) hw

/-- Sum of pure second partial derivatives equals the Euclidean Laplacian $\Delta u(x)$ for
$u \in C^2$ at `x`. -/
theorem sum_partialDeriv_two_eq_laplacian {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    ∑ j : Fin d, partialDeriv (Pi.single j 2) u x = Δ u x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ u) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
    exact h1.differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_two_single_eq]
  have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
    simp [b, EuclideanSpace.basisFun_apply]
  rw [hbj, iteratedFDeriv_two_apply]
  have hlin : (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ))) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ u := rfl
  rw [hlin, fderiv_comp x (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt hdiff']
  simp

/-- Multi-index linear differential operator
$(\mathcal{L} u)(\mathbf{x}) = \sum_{|\boldsymbol{\alpha}'| \le m}
  c_{\boldsymbol{\alpha}'}(\mathbf{x}) (\partial^{\boldsymbol{\alpha}'} u)(\mathbf{x})$. -/
noncomputable def linearDiffOp {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α' : MvPolynomial.PrincipalLattice d m, c α'.1 x * partialDeriv α'.1 u x

/-- Definitional formula for `linearDiffOp`. -/
theorem linearDiffOp_def {d : ℕ} (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearDiffOp c m u x =
      ∑ α' : MvPolynomial.PrincipalLattice d m, c α'.1 x * partialDeriv α'.1 u x := by
  rfl

/-- Additivity of `linearDiffOp c m` at `x` when `u` and `v` are smooth at every active order. -/
theorem linearDiffOp_add {d : ℕ} (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ α' : MvPolynomial.PrincipalLattice d m,
      c α'.1 x ≠ 0 → ContDiffAt ℝ (multiIndexOrder α'.1) u x)
    (hv : ∀ α' : MvPolynomial.PrincipalLattice d m,
      c α'.1 x ≠ 0 → ContDiffAt ℝ (multiIndexOrder α'.1) v x) :
    linearDiffOp c m (fun z ↦ u z + v z) x = linearDiffOp c m u x + linearDiffOp c m v x := by
  simp only [linearDiffOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  by_cases hc : c α'.1 x = 0
  · simp [hc]
  · rw [partialDeriv_add α'.1 (hu α' hc) (hv α' hc), mul_add]

/-- Homogeneity of `linearDiffOp c m` under scalar multiplication when `u` is smooth at every
active order. -/
theorem linearDiffOp_smul {d : ℕ} (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (a : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ α' : MvPolynomial.PrincipalLattice d m,
      c α'.1 x ≠ 0 → ContDiffAt ℝ (multiIndexOrder α'.1) u x) :
    linearDiffOp c m (fun z ↦ a * u z) x = a * linearDiffOp c m u x := by
  simp only [linearDiffOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  by_cases hc : c α'.1 x = 0
  · simp [hc]
  · rw [partialDeriv_smul α'.1 a (hu α' hc)]
    ring

/-- Finite-sum linearity of `linearDiffOp c m` at `x` when every summand is smooth at every
active multi-index order. -/
theorem linearDiffOp_finset_sum {d : ℕ} (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 x ≠ 0 →
      ∀ i ∈ s, ContDiffAt ℝ (multiIndexOrder α'.1) (g i) x) :
    linearDiffOp c m (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, linearDiffOp c m (g i) x := by
  simp only [linearDiffOp_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  by_cases hc : c α'.1 x = 0
  · simp [hc]
  · rw [partialDeriv_finset_sum α'.1 s (hg α' hc), Finset.mul_sum]

/-- Multi-index coefficients of the Laplace operator $\Delta$: $1$ on $2\mathbf{e}_j$ and $0$
elsewhere (`main.tex:246`). -/
def laplaceCoeff (d : ℕ) (α : Fin d → ℕ) (_ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, if α = Pi.single j 2 then 1 else 0

/-- Definitional formula for `laplaceCoeff`. -/
theorem laplaceCoeff_def (d : ℕ) (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    laplaceCoeff d α x = ∑ j : Fin d, if α = Pi.single j 2 then 1 else 0 := by rfl

/-- When $m \ge 2$ and $u$ is $C^2$ at $x$, `linearDiffOp (laplaceCoeff d) m u x = Δ u x`. -/
theorem linearDiffOp_laplaceCoeff_eq_laplacian {d m : ℕ} (hm : 2 ≤ m)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    linearDiffOp (laplaceCoeff d) m u x = Δ u x := by
  rw [linearDiffOp_def]
  simp_rw [laplaceCoeff_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsingle : ∀ j : Fin d,
      (∑ α' : MvPolynomial.PrincipalLattice d m,
        (if α'.1 = Pi.single j 2 then (1 : ℝ) else 0) * partialDeriv α'.1 u x) =
        partialDeriv (Pi.single j 2) u x := fun j ↦ by
    let αj : MvPolynomial.PrincipalLattice d m := ⟨Pi.single j 2, by simp [hm]⟩
    have huniv : ∀ α' : MvPolynomial.PrincipalLattice d m,
        (if α'.1 = Pi.single j 2 then (1 : ℝ) else 0) * partialDeriv α'.1 u x =
          if α' = αj then partialDeriv (Pi.single j 2) u x else 0 := fun α' ↦ by
      by_cases h : α' = αj
      · subst h; simp [αj]
      · have hne : α'.1 ≠ Pi.single j 2 := fun hh ↦ h (Subtype.ext hh)
        simp [h, hne]
    simp_rw [huniv]
    simp
  simp_rw [hsingle]
  exact sum_partialDeriv_two_eq_laplacian hu

/-- Multi-index coefficients of the Dirichlet trace operator $u(\mathbf{x})$: $1$ at
$\mathbf{0}_d$ and $0$ elsewhere (`main.tex:248`). -/
def dirichletCoeff (d : ℕ) (α : Fin d → ℕ) (_ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if α = 0 then 1 else 0

/-- Definitional formula for `dirichletCoeff`. -/
theorem dirichletCoeff_def (d : ℕ) (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletCoeff d α x = if α = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem linearDiffOp_dirichletCoeff_eq (d m : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearDiffOp (dirichletCoeff d) m u x = u x := by
  let α0 : MvPolynomial.PrincipalLattice d m := ⟨0, by simp⟩
  rw [linearDiffOp_def]
  have huniv : ∀ α' : MvPolynomial.PrincipalLattice d m,
      dirichletCoeff d α'.1 x * partialDeriv α'.1 u x = if α' = α0 then u x else 0 := fun α' ↦ by
    by_cases h : α' = α0
    · subst h; simp [α0, dirichletCoeff_def]
    · have hne : α'.1 ≠ 0 := fun hh ↦ h (Subtype.ext hh)
      simp [h, hne, dirichletCoeff_def]
  simp_rw [huniv]
  simp

/-- Multi-index coefficients of the directional (Neumann) derivative
$\langle \nabla u(\mathbf{x}), \mathbf{n}(\mathbf{x}) \rangle$: $[\mathbf{n}(\mathbf{x})]_i$ on
$\mathbf{e}_i$ and $0$ elsewhere (`main.tex:253`). -/
def neumannCoeff {d : ℕ} (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, if α = Pi.single i 1 then normal x i else 0

/-- Definitional formula for `neumannCoeff`. -/
theorem neumannCoeff_def {d : ℕ} (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    neumannCoeff normal α x = ∑ i : Fin d, if α = Pi.single i 1 then normal x i else 0 := by
  rfl

/-- When $m \ge 1$, `linearDiffOp (neumannCoeff normal) m u x = ⟪gradient u x, normal x⟫`
(`main.tex:255`). -/
theorem linearDiffOp_neumannCoeff_eq_inner_gradient {d m : ℕ} (hm : 1 ≤ m)
    (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearDiffOp (neumannCoeff normal) m u x = ⟪gradient u x, normal x⟫ := by
  rw [linearDiffOp_def]
  simp_rw [neumannCoeff_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsingle : ∀ i : Fin d,
      (∑ α' : MvPolynomial.PrincipalLattice d m,
        (if α'.1 = Pi.single i 1 then normal x i else 0) * partialDeriv α'.1 u x) =
        normal x i * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    let αi : MvPolynomial.PrincipalLattice d m := ⟨Pi.single i 1, by simp [hm]⟩
    have huniv : ∀ α' : MvPolynomial.PrincipalLattice d m,
        (if α'.1 = Pi.single i 1 then normal x i else 0) * partialDeriv α'.1 u x =
          if α' = αi then normal x i * partialDeriv (Pi.single i 1) u x else 0 := fun α' ↦ by
      by_cases h : α' = αi
      · subst h; simp [αi]
      · have hne : α'.1 ≠ Pi.single i 1 := fun hh ↦ h (Subtype.ext hh)
        simp [h, hne]
    simp_rw [huniv]
    simp [partialDeriv_single]
  simp_rw [hsingle]
  have hexpand : normal x = ∑ i : Fin d, normal x i • EuclideanSpace.single i (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (normal x)
    simpa [EuclideanSpace.basisFun_apply] using h.symm
  conv_rhs =>
    rw [hexpand, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm, inner_gradient_right]
  simp

end DiffOp

end Papers.arxiv_2607_14057
