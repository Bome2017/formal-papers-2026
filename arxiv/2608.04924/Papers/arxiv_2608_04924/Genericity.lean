module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import PaperLib.Combinatorics.OrientedMatroid.ConeFacePoset
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Oriented-Matroid Genericity and `RemarkGenericness`

Formalizes the constraint matrix $A_G$, oriented-matroid genericity (`de:Generic`), sign-pattern
equivalence $G \sim G'$, openness and density of genericity, face-poset and nonzero-slice
invariance (`RemarkGenericness`), and generic strict-interior properties from Section 2 of
Jan Draisma, Linda Hoyer, and Irem Portakal, *"On the dimensions of correlated equilibrium
polytopes of generic games"* (`arXiv:2608.04924`, CC BY 4.0).

## Main declarations

- `Papers.arxiv_2608_04924.ConstraintRow`, `Papers.arxiv_2608_04924.constraintMatrix`,
  `Papers.arxiv_2608_04924.sumWeightsLinear`,
  `Papers.arxiv_2608_04924.correlatedPolytope_eq_slicedPolyhedron`:
  the constraint matrix $A_G$ and identification of $P_G$ as a sliced polyhedron.
- `Papers.arxiv_2608_04924.IsGeneric`, `Papers.arxiv_2608_04924.SameSignPattern`,
  `Papers.arxiv_2608_04924.isOpen_setOf_isGeneric`,
  `Papers.arxiv_2608_04924.dense_setOf_isGeneric`,
  `Papers.arxiv_2608_04924.eventually_sameSignPattern_of_isGeneric`:
  oriented-matroid genericity, sign-pattern equivalence, openness, density, and local stability.
- `Papers.arxiv_2608_04924.remarkGenericness_one_orderIso`,
  `Papers.arxiv_2608_04924.remarkGenericness_one`,
  `Papers.arxiv_2608_04924.remarkGenericness_two`,
  `Papers.arxiv_2608_04924.remarkGenericness_three`:
  face-poset, affine-dimension, nonzero-slice, and subgame invariance under $G \sim G'$.
- `Papers.arxiv_2608_04924.exists_payoff_diff_ne_zero_of_isGeneric`,
  `Papers.arxiv_2608_04924.incentiveForm_ne_zero_on_fullDim_of_isGeneric`,
  `Papers.arxiv_2608_04924.exists_strict_interior_of_isFullDim_of_isGeneric`:
  strict-interior correlated equilibria in full-dimensional generic games.

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (`\label{de:Generic}`, lines 191–200): `ConstraintRow`, `constraintMatrix`,
  `IsGeneric`, `SameSignPattern`, `isOpen_setOf_isGeneric`, `dense_setOf_isGeneric`,
  `eventually_sameSignPattern_of_isGeneric`.
- Section 2 (`\label{RemarkGenericness}`, lines 229–262): `remarkGenericness_one_orderIso`,
  `remarkGenericness_one`, `remarkGenericness_two`, `remarkGenericness_three`.

## Formalization Notes

- None affecting theorem statements; in the proof of `\label{RemarkGenericness}`(3)
  (`arXiv_version.tex` line 255), the off-diagonal upper-right block of the lifted
  $D \times D$ minor can be nonzero, giving a block upper-triangular matrix whose determinant
  still equals $\det(\tilde{\delta})$.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section GenericityAndRemarks

/-- Row indices of the homogeneous constraint matrix $A_G$: incentive constraints $(i, k, \ell)$
with $k \ne \ell$, followed by nonnegativity rows $p_a \ge 0$. -/
abbrev ConstraintRow {ι : Type*} (S : ι → Type*) : Type _ :=
  (Σ i : ι, {kl : S i × S i // kl.1 ≠ kl.2}) ⊕ (∀ j, S j)

/-- Coefficient matrix $A_G$ of the cone spanned by $P_G \subseteq \mathbb{R}^D$. -/
def constraintMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) :
    Matrix (ConstraintRow S) (∀ j, S j) ℝ :=
  Matrix.of fun r a ↦ match r with
    | Sum.inl ⟨i, ⟨(k, l), _⟩⟩ => if a i = k then X i a - X i (Function.update a i l) else 0
    | Sum.inr b => if b = a then 1 else 0

theorem constraintMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) :
    constraintMatrix X = Matrix.of fun r a ↦ match r with
      | Sum.inl ⟨i, ⟨(k, l), _⟩⟩ => if a i = k then X i a - X i (Function.update a i l) else 0
      | Sum.inr b => if b = a then 1 else 0 := by
  rfl

@[simp]
theorem constraintMatrix_apply_inl {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ)
    (i : ι) (k l : S i) (hkl : k ≠ l) (a : ∀ j, S j) :
    constraintMatrix X (Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩) a =
      if a i = k then X i a - X i (Function.update a i l) else 0 := by
  rfl

@[simp]
theorem constraintMatrix_apply_inr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) (b a : ∀ j, S j) :
    constraintMatrix X (Sum.inr b) a = if b = a then 1 else 0 := by
  rfl

theorem mulVec_constraintMatrix_inl {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ)
    (p : (∀ j, S j) → ℝ) (i : ι) (k l : S i) (hkl : k ≠ l) :
    (constraintMatrix X *ᵥ p) (Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩) =
      incentiveForm X i k l (tensorSlice p i k) := by
  simp only [Matrix.mulVec, dotProduct, constraintMatrix_apply_inl, incentiveForm_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : ∀ j, S j ↦ a i = k))]
  · refine (Finset.sum_nbij (fun a ↦ combineAction i k a) ?_ ?_ ?_ ?_).symm
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, combineAction_self i k a⟩
    · intro a₁ _ a₂ _ h; ext j; simpa [combineAction_ne i k _ j.2] using congr_fun h j.1
    · intro a ha
      have hak := (Finset.mem_filter.mp ha).2
      refine ⟨fun j ↦ a j.1, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hji : j = i
      · rcases hji with rfl; simp [hak]
      · simp [hji]
    · intro a _
      have hupd : Function.update (combineAction i k a) i l = combineAction i l a := by
        ext j
        by_cases hji : j = i
        · rcases hji with rfl; simp
        · simp [hji]
      simp [combineAction_self, hupd, mul_comm]
  · intro a _ ha
    have hne : a i ≠ k := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hne]

@[simp]
theorem mulVec_constraintMatrix_inr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ)
    (p : (∀ j, S j) → ℝ) (b : ∀ j, S j) :
    (constraintMatrix X *ᵥ p) (Sum.inr b) = p b := by
  simp [Matrix.mulVec, dotProduct]

theorem constraintMatrix_submatrix_inr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) :
    (constraintMatrix X).submatrix Sum.inr id = (1 : Matrix (∀ j, S j) (∀ j, S j) ℝ) := by
  ext a b
  by_cases hab : a = b <;> simp [constraintMatrix_apply_inr, Matrix.one_apply, hab]

theorem constraintMatrix_fullColRank {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) :
    ∃ I₀ : (∀ j, S j) → ConstraintRow S,
      ((constraintMatrix X).submatrix I₀ id).det ≠ 0 :=
  ⟨Sum.inr, by rw [constraintMatrix_submatrix_inr, Matrix.det_one]; exact one_ne_zero⟩

/-- Sum-of-weights linear functional `L(p) = ∑ a, p a` used to slice the cone of `A_G`. -/
def sumWeightsLinear (α : Type*) [Fintype α] : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ a, p a
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

@[simp]
theorem sumWeightsLinear_apply {α : Type*} [Fintype α] (p : α → ℝ) :
    sumWeightsLinear α p = ∑ a, p a := by
  rfl

theorem sumWeightsLinear_cone_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ)
    (p : (∀ j, S j) → ℝ) (hp : ∀ r, 0 ≤ (constraintMatrix X *ᵥ p) r) :
    0 ≤ sumWeightsLinear (∀ j, S j) p ∧ (sumWeightsLinear (∀ j, S j) p = 0 → p = 0) := by
  have hnn : ∀ a, 0 ≤ p a := fun a ↦ by
    simpa [mulVec_constraintMatrix_inr] using hp (Sum.inr a)
  rw [sumWeightsLinear_apply]
  refine ⟨Finset.sum_nonneg fun a _ ↦ hnn a, fun h0 ↦ ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn a] at h0
  exact funext fun a ↦ h0 a (Finset.mem_univ a)

/-- Identification of $P_G$ as a sliced polyhedron of $A_G$ with $L(p) = \sum_a p_a = 1$. -/
theorem correlatedPolytope_eq_slicedPolyhedron {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (X : ι → (∀ j, S j) → ℝ) :
    correlatedPolytope X =
      OrientedMatroid.slicedPolyhedron (constraintMatrix X) (sumWeightsLinear (∀ j, S j)) := by
  ext p
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff, OrientedMatroid.mem_slicedPolyhedron_iff,
    sumWeightsLinear_apply]
  constructor
  · rintro ⟨⟨hnn, hsum⟩, hic⟩
    refine ⟨fun r ↦ ?_, hsum⟩
    rcases r with ⟨i, ⟨k, l⟩, hkl⟩ | b
    · rw [mulVec_constraintMatrix_inl]; exact hic i k l
    · rw [mulVec_constraintMatrix_inr]; exact hnn b
  · rintro ⟨hr, hsum⟩
    refine ⟨⟨fun a ↦ ?_, hsum⟩, fun i k l ↦ ?_⟩
    · simpa [mulVec_constraintMatrix_inr] using hr (Sum.inr a)
    · by_cases hkl : k = l
      · rw [hkl]; simp
      · simpa [mulVec_constraintMatrix_inl] using hr (Sum.inl ⟨i, ⟨k, l⟩, hkl⟩)

/-- **Definition (`de:Generic`)**: a game `(S, X)` is **generic** if every maximal minor of $A_G$
that is not identically zero across all payoff tensors $Y$ is nonzero at $X$. -/
def IsGeneric {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) : Prop :=
  ∀ I : (∀ j, S j) → ConstraintRow S,
    (∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0) →
      ((constraintMatrix X).submatrix I id).det ≠ 0

theorem isGeneric_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) :
    IsGeneric X =
      (∀ I : (∀ j, S j) → ConstraintRow S,
        (∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0) →
          ((constraintMatrix X).submatrix I id).det ≠ 0) := by
  rfl

/-- **Definition (`de:Generic`)**: sign-pattern equivalence $G \sim G'$ requiring all maximal
minors of $A_G$ and $A_{G'}$ to have identical signs. -/
def SameSignPattern {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X X' : ι → (∀ j, S j) → ℝ) : Prop :=
  ∀ I : (∀ j, S j) → ConstraintRow S,
    SignType.sign ((constraintMatrix X).submatrix I id).det =
      SignType.sign ((constraintMatrix X').submatrix I id).det

theorem sameSignPattern_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X X' : ι → (∀ j, S j) → ℝ) :
    SameSignPattern X X' =
      (∀ I : (∀ j, S j) → ConstraintRow S,
        SignType.sign ((constraintMatrix X).submatrix I id).det =
          SignType.sign ((constraintMatrix X').submatrix I id).det) := by
  rfl

theorem SameSignPattern.refl {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (X : ι → (∀ j, S j) → ℝ) :
    SameSignPattern X X := fun _ ↦ rfl

theorem SameSignPattern.symm {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X X' : ι → (∀ j, S j) → ℝ}
    (h : SameSignPattern X X') : SameSignPattern X' X := fun I ↦ (h I).symm

theorem SameSignPattern.trans {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X X' X'' : ι → (∀ j, S j) → ℝ}
    (h₁ : SameSignPattern X X') (h₂ : SameSignPattern X' X'') : SameSignPattern X X'' :=
  fun I ↦ (h₁ I).trans (h₂ I)

theorem SameSignPattern.isGeneric_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X X' : ι → (∀ j, S j) → ℝ}
    (h : SameSignPattern X X') : IsGeneric X ↔ IsGeneric X' := by
  refine forall_congr' fun I ↦ imp_congr_right fun _ ↦ ?_
  rw [ne_eq, ne_eq, ← sign_eq_zero_iff, h I, sign_eq_zero_iff]

private lemma continuous_minorDet {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (I : (∀ j, S j) → ConstraintRow S) :
    Continuous (fun Y : ι → (∀ j, S j) → ℝ ↦ ((constraintMatrix Y).submatrix I id).det) := by
  have hdet :
      (fun Y : ι → (∀ j, S j) → ℝ ↦ ((constraintMatrix Y).submatrix I id).det) =
        fun Y ↦ ∑ σ : Equiv.Perm (∀ j, S j),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, constraintMatrix Y (I (σ a)) a := by
    ext Y
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, id_eq]
  rw [hdet]
  have hterm : ∀ σ : Equiv.Perm (∀ j, S j),
      Continuous (fun Y : ι → (∀ j, S j) → ℝ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, constraintMatrix Y (I (σ a)) a) := by
    intro σ
    have hfac : ∀ a : ∀ j, S j,
        Continuous (fun Y : ι → (∀ j, S j) → ℝ ↦ constraintMatrix Y (I (σ a)) a) := by
      intro a
      cases hIa : I (σ a) with
      | inl kl =>
        rcases kl with ⟨i, ⟨k, l⟩, hkl⟩
        simp only [constraintMatrix_apply_inl]
        split_ifs
        · exact ((continuous_apply a).comp
            (continuous_apply i : Continuous fun Y : ι → ((∀ j, S j) → ℝ) ↦ Y i)).sub
            ((continuous_apply (Function.update a i l)).comp
              (continuous_apply i : Continuous fun Y : ι → ((∀ j, S j) → ℝ) ↦ Y i))
        · exact continuous_const
      | inr b => simp only [constraintMatrix_apply_inr]; exact continuous_const
    have hprod : ∀ s : Finset (∀ j, S j),
        Continuous (fun Y : ι → (∀ j, S j) → ℝ ↦ ∏ a ∈ s, constraintMatrix Y (I (σ a)) a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hfac a).mul ih
    exact Continuous.mul continuous_const (hprod Finset.univ)
  have hsum : ∀ s : Finset (Equiv.Perm (∀ j, S j)),
      Continuous (fun Y : ι → (∀ j, S j) → ℝ ↦
        ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, constraintMatrix Y (I (σ a)) a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert σ s hσ ih =>
      simp_rw [Finset.sum_insert hσ]
      exact (hterm σ).add ih
  exact hsum Finset.univ

/-- Genericity is an open condition in payoff space. -/
theorem isOpen_setOf_isGeneric {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :
    IsOpen {X : ι → (∀ j, S j) → ℝ | IsGeneric X} := by
  classical
  let Good := {I : (∀ j, S j) → ConstraintRow S |
    ∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0}
  have heq : {X : ι → (∀ j, S j) → ℝ | IsGeneric X} =
      ⋂ I ∈ Good.toFinset, {X | ((constraintMatrix X).submatrix I id).det ≠ 0} := by
    ext X
    simp [IsGeneric, Good]
  rw [heq]
  exact isOpen_biInter_finset fun I _ ↦
    isOpen_ne.preimage (continuous_minorDet I)

/-- Genericity is dense in payoff space. -/
theorem dense_setOf_isGeneric {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :
    Dense {X : ι → (∀ j, S j) → ℝ | IsGeneric X} := by
  classical
  let Good := {I : (∀ j, S j) → ConstraintRow S |
    ∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0}
  have heq : {X : ι → (∀ j, S j) → ℝ | IsGeneric X} =
      ⋂ I ∈ (Good.toFinset : Finset _), {X | ((constraintMatrix X).submatrix I id).det ≠ 0} := by
    ext X
    simp [IsGeneric, Good]
  rw [heq]
  suffices hfin : ∀ F : Finset ((∀ j, S j) → ConstraintRow S),
      (∀ I ∈ F, ∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0) →
      Dense (⋂ I ∈ F,
        {X : ι → (∀ j, S j) → ℝ | ((constraintMatrix X).submatrix I id).det ≠ 0}) by
    exact hfin Good.toFinset fun I hI ↦ (Set.mem_toFinset.mp hI)
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; simp [dense_univ]
  | @insert I F' hIF ih =>
    intro hgood
    have hF' : Dense (⋂ J ∈ F', {X | ((constraintMatrix X).submatrix J id).det ≠ 0}) :=
      ih fun J hJ ↦ hgood J (Finset.mem_insert_of_mem hJ)
    have hI_open : IsOpen {X : ι → (∀ j, S j) → ℝ |
        ((constraintMatrix X).submatrix I id).det ≠ 0} :=
      isOpen_ne.preimage (continuous_minorDet I)
    have hI_dense : Dense {X : ι → (∀ j, S j) → ℝ |
        ((constraintMatrix X).submatrix I id).det ≠ 0} := by
      obtain ⟨Y, hY⟩ := hgood I (Finset.mem_insert_self _ _)
      rw [Metric.dense_iff]
      intro X r hr
      let f (t : ℝ) : ℝ := ((constraintMatrix ((1 - t) • X + t • Y)).submatrix I id).det
      let P : Polynomial ℝ := ∑ σ : Equiv.Perm (∀ j, S j),
        Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a,
          match I (σ a) with
          | Sum.inl ⟨i, ⟨(k, l), _⟩⟩ =>
            if a i = k then
              Polynomial.C (X i a - X i (Function.update a i l)) * (1 - Polynomial.X) +
                Polynomial.C (Y i a - Y i (Function.update a i l)) * Polynomial.X
            else 0
          | Sum.inr b => Polynomial.C (if b = a then (1 : ℝ) else 0)
      have hP_eval (t : ℝ) : P.eval t = f t := by
        simp only [f, P, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply,
          id_eq, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        cases hIa : I (σ a) with
        | inl kl =>
          rcases kl with ⟨i, ⟨k, l⟩, hkl⟩
          simp only [constraintMatrix_apply_inl]
          split_ifs
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
              Polynomial.eval_X]
            ring
          · simp
        | inr b =>
          simp only [constraintMatrix_apply_inr, Polynomial.eval_C]
      have hP_ne0 : P ≠ 0 := by
        intro h0
        have hev : P.eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
        rw [hP_eval 1] at hev
        have h1 : (1 - (1 : ℝ)) • X + (1 : ℝ) • Y = Y := by simp
        exact hY (by simpa [f, h1] using hev)
      let δ : ℝ := min 1 (r / (dist Y X + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one
        (div_pos hr (add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one))
      have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ) δ, P.eval t ≠ 0 := by
        by_contra hno
        push Not at hno
        have hsub : Set.Ioo (0 : ℝ) δ ⊆ (P.roots.toFinset : Set ℝ) := fun t ht ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne0).mpr (hno t ht))
        exact (Set.Ioo_infinite hδ_pos).not_finite (P.roots.toFinset.finite_toSet.subset hsub)
      obtain ⟨t, ht, hPt⟩ := hex_t
      have hdist : dist ((1 - t) • X + t • Y) X < r := by
        have hsub : (1 - t) • X + t • Y - X = t • (Y - X) := by
          ext i a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.1.le, ← dist_eq_norm]
        calc t * dist Y X < δ * (dist Y X + 1) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2.le dist_nonneg)
                (mul_lt_mul_of_pos_left (by linarith) hδ_pos)
          _ ≤ (r / (dist Y X + 1)) * (dist Y X + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _)
                (by linarith [dist_nonneg (x := Y) (y := X)])
          _ = r := div_mul_cancel₀ r (by linarith [dist_nonneg (x := Y) (y := X)])
      rw [hP_eval t] at hPt
      exact ⟨(1 - t) • X + t • Y, Metric.mem_ball.mpr hdist, hPt⟩
    rw [Finset.set_biInter_insert]
    exact hI_dense.inter_of_isOpen_left hF' hI_open

/-- Local constancy of `SameSignPattern` and `IsGeneric` around any generic game. -/
theorem eventually_sameSignPattern_of_isGeneric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {X : ι → (∀ j, S j) → ℝ} (hX : IsGeneric X) :
    ∀ᶠ X' in nhds X, IsGeneric X' ∧ SameSignPattern X X' := by
  classical
  have hopen : ∀ I : (∀ j, S j) → ConstraintRow S,
      ∀ᶠ X' in nhds X,
        SignType.sign ((constraintMatrix X).submatrix I id).det =
          SignType.sign ((constraintMatrix X').submatrix I id).det := by
    intro I
    by_cases hgood : ∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0
    · have hdetX : ((constraintMatrix X).submatrix I id).det ≠ 0 := hX I hgood
      rcases lt_or_gt_of_ne hdetX with hneg | hpos
      · have hev : ∀ᶠ X' in nhds X, ((constraintMatrix X').submatrix I id).det < 0 :=
          (continuous_minorDet I).continuousAt.eventually (gt_mem_nhds hneg)
        exact hev.mono fun X' hX' ↦ by rw [sign_neg hneg, sign_neg hX']
      · have hev : ∀ᶠ X' in nhds X, 0 < ((constraintMatrix X').submatrix I id).det :=
          (continuous_minorDet I).continuousAt.eventually (lt_mem_nhds hpos)
        exact hev.mono fun X' hX' ↦ by rw [sign_pos hpos, sign_pos hX']
    · push Not at hgood
      exact Filter.Eventually.of_forall fun X' ↦ by rw [hgood X, hgood X']
  exact (Filter.eventually_all.mpr hopen).mono fun X' hsign ↦
    ⟨(SameSignPattern.isGeneric_iff hsign).mp hX, hsign⟩

/-- **Remark (`RemarkGenericness`, item 1)**: games with the same oriented-matroid sign pattern
have canonically order-isomorphic face posets, are combinatorially equivalent, and have equal
correlated-polytope affine dimension. -/
noncomputable def remarkGenericness_one_orderIso {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {X X' : ι → (∀ j, S j) → ℝ} (h : SameSignPattern X X') :
    {F : Set ((∀ j, S j) → ℝ) // Convex.IsFace (correlatedPolytope X) F} ≃o
      {F' : Set ((∀ j, S j) → ℝ) // Convex.IsFace (correlatedPolytope X') F'} := by
  have heq1 := correlatedPolytope_eq_slicedPolyhedron X
  have heq2 := correlatedPolytope_eq_slicedPolyhedron X'
  let e := OrientedMatroid.slicedPolyhedronFaceOrderIso
    (constraintMatrix_fullColRank X) h (sumWeightsLinear_cone_pos X)
    (sumWeightsLinear_cone_pos X')
  exact
    { toFun := fun F ↦
        ⟨(e ⟨F.1, by rw [← heq1]; exact F.2⟩).1,
          by rw [heq2]; exact (e ⟨F.1, by rw [← heq1]; exact F.2⟩).2⟩
      invFun := fun F' ↦
        ⟨(e.symm ⟨F'.1, by rw [← heq2]; exact F'.2⟩).1,
          by rw [heq1]; exact (e.symm ⟨F'.1, by rw [← heq2]; exact F'.2⟩).2⟩
      left_inv := fun F ↦ by
        apply Subtype.ext
        have he : (⟨(e ⟨F.1, by rw [← heq1]; exact F.2⟩).1,
            by exact (e ⟨F.1, by rw [← heq1]; exact F.2⟩).2⟩ :
            {F' // Convex.IsFace (OrientedMatroid.slicedPolyhedron
              (constraintMatrix X') (sumWeightsLinear (∀ j, S j))) F'}) =
            e ⟨F.1, by rw [← heq1]; exact F.2⟩ := Subtype.ext rfl
        dsimp only
        rw [he]
        exact congrArg Subtype.val (e.left_inv ⟨F.1, by rw [← heq1]; exact F.2⟩)
      right_inv := fun F' ↦ by
        apply Subtype.ext
        have he : (⟨(e.symm ⟨F'.1, by rw [← heq2]; exact F'.2⟩).1,
            by exact (e.symm ⟨F'.1, by rw [← heq2]; exact F'.2⟩).2⟩ :
            {F // Convex.IsFace (OrientedMatroid.slicedPolyhedron
              (constraintMatrix X) (sumWeightsLinear (∀ j, S j))) F}) =
            e.symm ⟨F'.1, by rw [← heq2]; exact F'.2⟩ := Subtype.ext rfl
        dsimp only
        rw [he]
        exact congrArg Subtype.val (e.right_inv ⟨F'.1, by rw [← heq2]; exact F'.2⟩)
      map_rel_iff' := fun {F₁ F₂} ↦
        e.map_rel_iff (a := ⟨F₁.1, by rw [← heq1]; exact F₁.2⟩)
          (b := ⟨F₂.1, by rw [← heq1]; exact F₂.2⟩) }

theorem remarkGenericness_one {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {X X' : ι → (∀ j, S j) → ℝ} (h : SameSignPattern X X') :
    Convex.CombinatoriallyEquivalent (correlatedPolytope X) (correlatedPolytope X') ∧
      Convex.affineDim (correlatedPolytope X) = Convex.affineDim (correlatedPolytope X') := by
  refine ⟨⟨remarkGenericness_one_orderIso h⟩, ?_⟩
  rw [correlatedPolytope_eq_slicedPolyhedron X, correlatedPolytope_eq_slicedPolyhedron X']
  rcases (OrientedMatroid.slicedPolyhedron (constraintMatrix X)
      (sumWeightsLinear (∀ j, S j))).eq_empty_or_nonempty with h0 | hne
  · have h0' : OrientedMatroid.slicedPolyhedron (constraintMatrix X')
        (sumWeightsLinear (∀ j, S j)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x' hx'
      obtain ⟨x, hx⟩ := (OrientedMatroid.slicedPolyhedron_nonempty_iff_of_sign_det_eq
        (constraintMatrix_fullColRank X) h (sumWeightsLinear_cone_pos X)
        (sumWeightsLinear_cone_pos X')).mpr ⟨x', hx'⟩
      exact (Set.eq_empty_iff_forall_notMem.mp h0 x) hx
    rw [h0, h0']
  · exact OrientedMatroid.slicedPolyhedron_affineDim_eq_of_sign_det_eq
      (constraintMatrix_fullColRank X) h (sumWeightsLinear_cone_pos X)
      (sumWeightsLinear_cone_pos X') hne

/-- **Remark (`RemarkGenericness`, item 2)**: existence of a correlated equilibrium with nonzero
`k`-th slice in direction `i` is preserved under `SameSignPattern`. -/
theorem remarkGenericness_two {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X X' : ι → (∀ j, S j) → ℝ}
    (h : SameSignPattern X X') (i : ι) (k : S i) :
    (∃ p ∈ correlatedPolytope X, tensorSlice p i k ≠ 0) ↔
      (∃ q ∈ correlatedPolytope X', tensorSlice q i k ≠ 0) := by
  have heq : ∀ (Y : ι → (∀ j, S j) → ℝ),
      (∃ p ∈ correlatedPolytope Y, tensorSlice p i k ≠ 0) ↔
        ∃ a : OtherStrategies S i,
          ∃ p ∈ OrientedMatroid.slicedPolyhedron (constraintMatrix Y)
            (sumWeightsLinear (∀ j, S j)),
            0 < (constraintMatrix Y *ᵥ p) (Sum.inr (combineAction i k a)) := by
    intro Y
    constructor
    · rintro ⟨p, hp, hk0⟩
      have hnn := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).1
      have hex : ∃ a : OtherStrategies S i, tensorSlice p i k a ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hk0 (funext hnone)
      obtain ⟨a, ha⟩ := hex
      refine ⟨a, p, correlatedPolytope_eq_slicedPolyhedron Y ▸ hp, ?_⟩
      rw [mulVec_constraintMatrix_inr, ← tensorSlice_apply p i k a]
      exact lt_of_le_of_ne (tensorSlice_nonneg hnn i k a) ha.symm
    · rintro ⟨a, p, hp, hpos⟩
      refine ⟨p, correlatedPolytope_eq_slicedPolyhedron Y ▸ hp, fun h0 ↦ ?_⟩
      rw [mulVec_constraintMatrix_inr] at hpos
      have hpa : tensorSlice p i k a = 0 := congr_fun h0 a
      rw [tensorSlice_apply] at hpa
      linarith
  rw [heq X, heq X']
  refine exists_congr fun a ↦ ?_
  exact OrientedMatroid.slicedPolyhedron_positivity_iff_of_sign_det_eq
    (constraintMatrix_fullColRank X) h (sumWeightsLinear_cone_pos X)
    (sumWeightsLinear_cone_pos X') (Sum.inr (combineAction i k a))

private lemma det_eq_toBlock_mul_of_lower_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (p : α → Prop) [DecidablePred p]
    (hlower : M.toBlock (fun a ↦ ¬ p a) p = 0) :
    M.det = (M.toBlock p p).det * (M.toBlock (fun a ↦ ¬ p a) (fun a ↦ ¬ p a)).det := by
  let e : {a // p a} ⊕ {a // ¬ p a} ≃ α := Equiv.sumCompl p
  have hsub : M.submatrix e e =
      Matrix.fromBlocks (M.toBlock p p) (M.toBlock p (fun a ↦ ¬ p a))
        0 (M.toBlock (fun a ↦ ¬ p a) (fun a ↦ ¬ p a)) := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [Matrix.toBlock_apply, e]
    · simp [Matrix.toBlock_apply, e]
    · have h0 := congr_fun (congr_fun hlower ⟨i, hi⟩) ⟨j, hj⟩
      simpa [Matrix.toBlock_apply, e] using h0
    · simp [Matrix.toBlock_apply, e]
  rw [← Matrix.det_submatrix_equiv_self e M, hsub]
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _

private def liftConstraintRow {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (r : ConstraintRow (fun j ↦ ↥(T j))) : ConstraintRow S :=
  match r with
  | Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩ => Sum.inl ⟨i, ⟨(k.1, l.1), fun h ↦ hkl (Subtype.ext h)⟩⟩
  | Sum.inr b => Sum.inr (fun j ↦ (b j).1)

private lemma det_submatrix_liftConstraintRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (T : ∀ i, Finset (S i)) (X : ι → (∀ j, S j) → ℝ)
    (I_tilde : (∀ j, ↥(T j)) → ConstraintRow (fun j ↦ ↥(T j))) :
    let I : (∀ j, S j) → ConstraintRow S := fun a ↦
      if ha : ∀ j, a j ∈ T j then liftConstraintRow T (I_tilde (fun j ↦ ⟨a j, ha j⟩))
      else Sum.inr a
    ((constraintMatrix X).submatrix I id).det =
      ((constraintMatrix (subgamePayoff T X)).submatrix I_tilde id).det := by
  classical
  intro I
  let p : (∀ j, S j) → Prop := fun a ↦ ∀ j, a j ∈ T j
  let M : Matrix (∀ j, S j) (∀ j, S j) ℝ := (constraintMatrix X).submatrix I id
  have hlower : M.toBlock (fun j ↦ ¬ p j) p = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha_not : ¬ ∀ j, a j ∈ T j := ha
    have hne : a ≠ b := fun hab ↦ ha_not (hab ▸ hb)
    simp [M, Matrix.toBlock_apply, I, ha_not, hne]
  have hdiag : M.toBlock (fun j ↦ ¬ p j) (fun j ↦ ¬ p j) = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha_not : ¬ ∀ j, a j ∈ T j := ha
    have hIa : I a = Sum.inr a := by simp [I, ha_not]
    simp [M, Matrix.toBlock_apply, hIa, Matrix.one_apply, Subtype.ext_iff]
  have hdet := det_eq_toBlock_mul_of_lower_zero M p hlower
  rw [hdiag, Matrix.det_one, mul_one] at hdet
  rw [hdet]
  let e : (∀ j, ↥(T j)) ≃ {a : ∀ j, S j // p a} :=
    { toFun := fun a ↦ ⟨fun j ↦ (a j).1, fun j ↦ (a j).2⟩
      invFun := fun a j ↦ ⟨a.1 j, a.2 j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_submatrix_equiv_self e (M.toBlock p p)]
  congr 1
  ext a b
  have ha : ∀ j, (a j).1 ∈ T j := fun j ↦ (a j).2
  have hIa_lift : I (e a).1 = liftConstraintRow T (I_tilde a) := by simp [e, I, ha]
  have heb : (e b).1 = fun j ↦ (b j).1 := rfl
  simp only [Matrix.submatrix_apply, id_eq, Matrix.toBlock_apply, M, hIa_lift, heb]
  cases hIa : I_tilde a with
  | inl kl =>
    rcases kl with ⟨i, ⟨k, l⟩, hkl⟩
    simp only [liftConstraintRow, constraintMatrix_apply_inl, subgamePayoff_apply]
    have hact : (b i).1 = k.1 ↔ b i = k := Subtype.ext_iff.symm
    split_ifs with h1 h2 h2
    · have hupd : Function.update (fun j ↦ (b j).1) i l.1 =
          fun j ↦ (Function.update b i l j).1 := by
        ext j
        by_cases hji : j = i
        · rcases hji with rfl; simp
        · simp [hji]
      rw [hupd]
    · exact False.elim (h2 (hact.mp h1))
    · exact False.elim (h1 (hact.mpr h2))
    · rfl
  | inr c =>
    simp only [liftConstraintRow, constraintMatrix_apply_inr]
    have hfun : (fun j ↦ (c j).1) = (fun j ↦ (b j).1) ↔ c = b :=
      ⟨fun h ↦ funext fun j ↦ Subtype.ext (congr_fun h j), fun h ↦ by subst h; rfl⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hfun.mp h1))
    · exact False.elim (h1 (hfun.mpr h2))
    · rfl

/-- **Remark (`RemarkGenericness`, item 3)**: subgames of generic games are generic, and
sign-pattern equivalence passes to subgames. -/
theorem remarkGenericness_three {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i)) :
    (∀ X : ι → (∀ j, S j) → ℝ, IsGeneric X → IsGeneric (subgamePayoff T X)) ∧
      (∀ X X' : ι → (∀ j, S j) → ℝ, SameSignPattern X X' →
        SameSignPattern (subgamePayoff T X) (subgamePayoff T X')) := by
  classical
  refine ⟨fun X hX I_tilde ⟨Y_tilde, hY⟩ ↦ ?_, fun X X' hsim I_tilde ↦ ?_⟩
  · let I : (∀ j, S j) → ConstraintRow S := fun a ↦
      if ha : ∀ j, a j ∈ T j then liftConstraintRow T (I_tilde (fun j ↦ ⟨a j, ha j⟩))
      else Sum.inr a
    let Y : ι → (∀ j, S j) → ℝ := fun i a ↦
      if ha : ∀ j, a j ∈ T j then Y_tilde i (fun j ↦ ⟨a j, ha j⟩) else 0
    have hY_ext : subgamePayoff T Y = Y_tilde := by
      ext i a
      simp [Y, subgamePayoff_apply, fun j ↦ (a j).2]
    have hdetY : ((constraintMatrix Y).submatrix I id).det ≠ 0 := by
      rw [det_submatrix_liftConstraintRow T Y I_tilde, hY_ext]
      exact hY
    rw [← det_submatrix_liftConstraintRow T X I_tilde]
    exact hX I ⟨Y, hdetY⟩
  · let I : (∀ j, S j) → ConstraintRow S := fun a ↦
      if ha : ∀ j, a j ∈ T j then liftConstraintRow T (I_tilde (fun j ↦ ⟨a j, ha j⟩))
      else Sum.inr a
    rw [← det_submatrix_liftConstraintRow T X I_tilde,
      ← det_submatrix_liftConstraintRow T X' I_tilde]
    exact hsim I

/-- In a generic game, distinct pure strategies `k ≠ l` of player `i` never yield identically zero
payoff difference `(X i (combineAction i k a) - X i (combineAction i l a))`. -/
theorem exists_payoff_diff_ne_zero_of_isGeneric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Nonempty (S i)] {X : ι → (∀ j, S j) → ℝ} (hX : IsGeneric X)
    (i : ι) {k l : S i} (hkl : k ≠ l) :
    ∃ a : OtherStrategies S i, X i (combineAction i k a) - X i (combineAction i l a) ≠ 0 := by
  classical
  let a₀ : OtherStrategies S i := fun j ↦ Classical.arbitrary (S j.1)
  let c₀ : ∀ j, S j := combineAction i k a₀
  let I : (∀ j, S j) → ConstraintRow S := fun a ↦
    if a = c₀ then Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩ else Sum.inr a
  have hgood : ∃ Y : ι → (∀ j, S j) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0 := by
    let Y : ι → (∀ j, S j) → ℝ := fun _ a ↦ if a i = k then 1 else 0
    refine ⟨Y, ?_⟩
    have hdet1 : ((constraintMatrix Y).submatrix I id).det = 1 := by
      rw [Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul]
      have hterm : ∀ σ : Equiv.Perm (∀ j, S j), σ ≠ 1 →
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ a, ((constraintMatrix Y).submatrix I id) (σ a) a = 0 := by
        intro σ hσ
        suffices hzero : ∃ a : ∀ j, S j, ((constraintMatrix Y).submatrix I id) (σ a) a = 0 by
          obtain ⟨a, ha⟩ := hzero
          rw [Finset.prod_eq_zero
            (f := fun x ↦ ((constraintMatrix Y).submatrix I id) (σ x) x)
            (Finset.mem_univ a) ha, mul_zero]
        by_cases hsc : σ c₀ = c₀
        · have hex : ∃ a, σ a ≠ a := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          obtain ⟨a, ha⟩ := hex
          have hne_c : σ a ≠ c₀ := fun h ↦ by
            have hinj := σ.injective (h.trans hsc.symm)
            exact ha (hinj ▸ hsc)
          refine ⟨a, ?_⟩
          simp [Matrix.submatrix_apply, I, hne_c, constraintMatrix_apply_inr, ha]
        · refine ⟨c₀, ?_⟩
          simp [Matrix.submatrix_apply, I, hsc, constraintMatrix_apply_inr]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (∀ j, S j))]
      · have hIc₀ : I c₀ = Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩ := by simp [I]
        have hfac : ∀ a : ∀ j, S j, constraintMatrix Y (I a) a = 1 := by
          intro a
          by_cases ha : a = c₀
          · rcases ha with rfl
            simp [hIc₀, c₀, Y, hkl.symm]
          · simp [I, ha, constraintMatrix_apply_inr]
        simp [Matrix.submatrix_apply, hfac]
      · intro σ _ hσ; exact hterm σ hσ
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdet1]
    exact one_ne_zero
  have hne := hX I hgood
  by_contra hall
  push Not at hall
  have hzero_row : ∀ a : ∀ j, S j, ((constraintMatrix X).submatrix I id) c₀ a = 0 := by
    intro a
    have hIc₀ : I c₀ = Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩ := by
      dsimp [I]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    simp only [Matrix.submatrix_apply, id_eq, hIc₀, constraintMatrix_apply_inl]
    split_ifs with ha
    · have hcomb : a = combineAction i k (fun j ↦ a j.1) := by
        ext j
        by_cases hji : j = i
        · rcases hji with rfl; simp [ha]
        · simp [hji]
      have hupd : Function.update (combineAction i k (fun j ↦ a j.1)) i l =
          combineAction i l (fun j ↦ a j.1) := by
        ext j
        by_cases hji : j = i
        · rcases hji with rfl; simp
        · simp [hji]
      rw [hcomb, hupd]
      exact hall (fun j ↦ a j.1)
    · rfl
  exact hne (Matrix.det_eq_zero_of_row_eq_zero c₀ hzero_row)

/-- In a generic game, for any `i` and `k ≠ l`, the linear functional
`p ↦ incentiveForm X i k l (tensorSlice p i k)` is non-constant on `{p | ∑ a, p a = 1}`. -/
theorem incentiveForm_ne_zero_on_fullDim_of_isGeneric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Nonempty (S i)] {X : ι → (∀ j, S j) → ℝ} (hX : IsGeneric X)
    (hfull : IsFullDimCorrelatedPolytope X) (i : ι) {k l : S i} (hkl : k ≠ l) :
    ∃ p ∈ correlatedPolytope X, 0 < incentiveForm X i k l (tensorSlice p i k) := by
  classical
  by_contra hno
  push Not at hno
  have hzero : ∀ p ∈ correlatedPolytope X, incentiveForm X i k l (tensorSlice p i k) = 0 :=
    fun p hp ↦ le_antisymm (hno p hp) ((mem_correlatedPolytope_iff.mp hp).2 i k l)
  obtain ⟨a₀, ha₀⟩ := exists_payoff_diff_ne_zero_of_isGeneric hX i hkl
  let L : ((∀ j, S j) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ incentiveForm X i k l (tensorSlice p i k)
      map_add' := fun p q ↦ by simp [map_add]
      map_smul' := fun c p ↦ by simp [map_smul] }
  let c₁ : ∀ j, S j := combineAction i k a₀
  let c₂ : ∀ j, S j := combineAction i l a₀
  let v : (∀ j, S j) → ℝ := Pi.single c₁ 1 - Pi.single c₂ 1
  have hv_sum : sumWeightsLinear (∀ j, S j) v = 0 := by
    simp [v, sumWeightsLinear_apply]
  have hH_eq : vectorSpan ℝ (correlatedPolytope X) =
      LinearMap.ker (sumWeightsLinear (∀ j, S j)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨p, hp, q, hq, rfl⟩
      simp [LinearMap.mem_ker,
        (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).2,
        (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq).1).2]
    · have hsurj : LinearMap.range (sumWeightsLinear (∀ j, S j)) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro r
        exact ⟨Pi.single c₁ r, by simp [sumWeightsLinear_apply]⟩
      have hrk := (sumWeightsLinear (∀ j, S j)).finrank_range_add_finrank_ker
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk
      have hdim := hfull
      rw [isFullDimCorrelatedPolytope_def, Convex.affineDim_def] at hdim
      omega
  have hv_mem : v ∈ vectorSpan ℝ (correlatedPolytope X) := by
    rw [hH_eq, LinearMap.mem_ker]; exact hv_sum
  have hL_ker : vectorSpan ℝ (correlatedPolytope X) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    dsimp only
    rw [vsub_eq_sub]
    change p - q ∈ L.ker
    rw [LinearMap.mem_ker]
    have hLp : L p = 0 := hzero p hp
    have hLq : L q = 0 := hzero q hq
    rw [map_sub, hLp, hLq, sub_zero]
  have hLv : L v = 0 := hL_ker hv_mem
  have hv_slice : tensorSlice v i k = Pi.single a₀ (1 : ℝ) := by
    ext a
    simp only [v, tensorSlice_apply, Pi.sub_apply, Pi.single_apply, c₁, c₂]
    have h1 : combineAction i k a = combineAction i k a₀ ↔ a = a₀ := by
      refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by rcases h with rfl; rfl⟩
      simpa [combineAction_ne i k _ j.2] using congr_fun h j.1
    have h2 : ¬ combineAction i k a = combineAction i l a₀ := fun h ↦ by
      have := congr_fun h i
      simp only [combineAction_self] at this
      exact hkl this
    simp [h1, h2]
  have hLv_eq : L v = X i (combineAction i k a₀) - X i (combineAction i l a₀) := by
    change incentiveForm X i k l (tensorSlice v i k) = _
    rw [hv_slice, incentiveForm_apply, Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha; simp [ha]
    · intro ha; exact absurd (Finset.mem_univ a₀) ha
  exact ha₀ (hLv_eq.symm.trans hLv)

/-- In a generic game with full-dimensional correlated equilibrium polytope, there exists a
correlated equilibrium with all entries strictly positive and all `k ≠ l` incentive constraints
strictly positive. -/
theorem exists_strict_interior_of_isFullDim_of_isGeneric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Nonempty (S i)] {X : ι → (∀ j, S j) → ℝ} (hX : IsGeneric X)
    (hfull : IsFullDimCorrelatedPolytope X) :
    ∃ p ∈ correlatedPolytope X, (∀ a, 0 < p a) ∧
      (∀ i (k l : S i), k ≠ l → 0 < incentiveForm X i k l (tensorSlice p i k)) := by
  classical
  have ha_pos : ∀ a : ∀ j, S j, ∃ p ∈ correlatedPolytope X, 0 < p a := by
    intro a
    by_contra hno
    push Not at hno
    have ha0 : ∀ p ∈ correlatedPolytope X, p a = 0 :=
      fun p hp ↦ le_antisymm (hno p hp)
        ((mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).1 a)
    obtain ⟨p₀, hp₀⟩ := nonempty_correlatedPolytope X
    have hH_eq : vectorSpan ℝ (correlatedPolytope X) =
        LinearMap.ker (sumWeightsLinear (∀ j, S j)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [vectorSpan_def, Submodule.span_le]
        rintro w ⟨p, hp, q, hq, rfl⟩
        simp [LinearMap.mem_ker,
          (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).2,
          (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq).1).2]
      · have hsurj : LinearMap.range (sumWeightsLinear (∀ j, S j)) = ⊤ := by
          rw [LinearMap.range_eq_top]
          intro r
          exact ⟨Pi.single a r, by simp [sumWeightsLinear_apply]⟩
        have hrk := (sumWeightsLinear (∀ j, S j)).finrank_range_add_finrank_ker
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk
        have hdim := hfull
        rw [isFullDimCorrelatedPolytope_def, Convex.affineDim_def] at hdim
        omega
    rcases (eq_or_ne (Fintype.card (∀ j, S j)) 1) with hcard1 | hcard_ne1
    · have : Subsingleton (∀ j, S j) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have hp0a : p₀ a = 1 := by
        rw [← Fintype.sum_subsingleton p₀ a]
        exact (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp₀).1).2
      have := ha0 p₀ hp₀
      linarith
    · have hcard2 : 2 ≤ Fintype.card (∀ j, S j) := by
        have : 0 < Fintype.card (∀ j, S j) := Fintype.card_pos; omega
      have : Nontrivial (∀ j, S j) := Fintype.one_lt_card_iff_nontrivial.mp hcard2
      obtain ⟨b, hab⟩ : ∃ b : ∀ j, S j, b ≠ a := exists_ne a
      let v : (∀ j, S j) → ℝ := Pi.single a 1 - Pi.single b 1
      have hv_ker : v ∈ vectorSpan ℝ (correlatedPolytope X) := by
        rw [hH_eq, LinearMap.mem_ker]; simp [v, sumWeightsLinear_apply]
      have hcoord : vectorSpan ℝ (correlatedPolytope X) ≤
          LinearMap.ker (LinearMap.proj a : ((∀ j, S j) → ℝ) →ₗ[ℝ] ℝ) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro w ⟨p, hp, q, hq, rfl⟩
        simp [LinearMap.mem_ker, ha0 p hp, ha0 q hq]
      have hv0 := hcoord hv_ker
      simp [LinearMap.mem_ker, v, hab.symm] at hv0
  have h1 : ∀ a : ∀ j, S j, ∃ p ∈ correlatedPolytope X, 0 < p a := ha_pos
  have h2 : ∀ (c : Σ i : ι, {kl : S i × S i // kl.1 ≠ kl.2}),
      ∃ p ∈ correlatedPolytope X,
        0 < incentiveForm X c.1 c.2.1.1 c.2.1.2 (tensorSlice p c.1 c.2.1.1) :=
    fun c ↦ incentiveForm_ne_zero_on_fullDim_of_isGeneric hX hfull c.1 c.2.2
  choose pa hpa_mem hpa_pos using h1
  choose pc hpc_mem hpc_pos using h2
  let m₁ := Fintype.card (∀ j, S j)
  let m₂ := Fintype.card (Σ i : ι, {kl : S i × S i // kl.1 ≠ kl.2})
  let N : ℝ := (m₁ : ℝ) + (m₂ : ℝ)
  have hN_pos : 0 < N := by
    have hm1 : 0 < m₁ := Fintype.card_pos
    dsimp [N]; positivity
  let p : (∀ j, S j) → ℝ :=
    N⁻¹ • ((∑ a, pa a) + ∑ c, pc c)
  have hp_mem : p ∈ correlatedPolytope X := by
    let idx := (∀ j, S j) ⊕ (Σ i : ι, {kl : S i × S i // kl.1 ≠ kl.2})
    let pts : idx → ((∀ j, S j) → ℝ) := Sum.elim pa pc
    have hcard_idx : (Fintype.card idx : ℝ) = N := by
      simp [idx, N, m₁, m₂, Fintype.card_sum, Nat.cast_add]
    have hsum_w : ∑ _ : idx, N⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx, mul_inv_cancel₀ hN_pos.ne']
    have hp_eq : p = Finset.univ.centerMass (fun _ : idx ↦ N⁻¹) pts := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_w]
      dsimp only [p, pts]
      rw [← Finset.smul_sum, Fintype.sum_sum_type]
      simp [smul_add]
    rw [hp_eq]
    refine (convex_correlatedPolytope X).centerMass_mem
      (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) (hsum_w.symm ▸ zero_lt_one)
      (fun x _ ↦ ?_)
    rcases x with a | c
    · exact hpa_mem a
    · exact hpc_mem c
  refine ⟨p, hp_mem, fun a ↦ ?_, fun i k l hkl ↦ ?_⟩
  · have hpos1 : 0 < ∑ a', pa a' a :=
      Finset.sum_pos' (fun a' _ ↦
        (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp (hpa_mem a')).1).1 a)
        ⟨a, Finset.mem_univ a, hpa_pos a⟩
    have hpos2 : 0 ≤ ∑ c, pc c a :=
      Finset.sum_nonneg fun c _ ↦
        (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp (hpc_mem c)).1).1 a
    simp only [p, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
    exact mul_pos (inv_pos.mpr hN_pos) (add_pos_of_pos_of_nonneg hpos1 hpos2)
  · let c₀ : Σ i : ι, {kl : S i × S i // kl.1 ≠ kl.2} := ⟨i, ⟨(k, l), hkl⟩⟩
    have hslice : tensorSlice p i k = N⁻¹ • ((∑ a', tensorSlice (pa a') i k) +
        ∑ c, tensorSlice (pc c) i k) := by
      ext x
      simp only [p, tensorSlice_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
    rw [hslice, map_smul, smul_eq_mul, map_add, map_sum, map_sum]
    have h1 : 0 ≤ ∑ a', incentiveForm X i k l (tensorSlice (pa a') i k) :=
      Finset.sum_nonneg fun a' _ ↦ (mem_correlatedPolytope_iff.mp (hpa_mem a')).2 i k l
    have h2 : 0 < ∑ c, incentiveForm X i k l (tensorSlice (pc c) i k) :=
      Finset.sum_pos' (fun c _ ↦ (mem_correlatedPolytope_iff.mp (hpc_mem c)).2 i k l)
        ⟨c₀, Finset.mem_univ c₀, hpc_pos c₀⟩
    exact mul_pos (inv_pos.mpr hN_pos) (add_pos_of_nonneg_of_pos h1 h2)

end GenericityAndRemarks

end Papers.arxiv_2608_04924

end
