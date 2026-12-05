module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.MainDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cartesian Products of Abelian Cayley Graphs and Tensor Product Comparison

This module formalizes Section 10 of `arXiv:2609.09222`:

1. **Cartesian connection sets and box product isomorphism** (`cartesianConnectionSet`,
   `isSymmetricConnectionSet_cartesianConnectionSet`, `cayleyCartesianIso`,
   `adjMatrix_cartesianConnectionSet_eq_kroneckerMap`,
   `adjMatrix_cartesianConnectionSet_eq_kronecker`): shows that
   $\mathrm{Cay}(G_1 \times G_2, (S_1 \times \{0\}) \cup (\{0\} \times S_2))$ is isomorphic to the
   graph Cartesian product $\mathrm{Cay}(G_1, S_1) \,\square\, \mathrm{Cay}(G_2, S_2)$, with
   adjacency matrix $A_1 \otimes I_2 + I_1 \otimes A_2$.
2. **Proposition 10.1** (`prodAddChar`, `addCharProdEquiv`,
   `charSum_cartesianConnectionSet`, `charSum_cartesian_mem_maximalRealSubfield`): characterizes
   characters of $G_1 \times G_2$ as products $(\chi_1, \chi_2)$, proves
   $\lambda_{(\chi_1, \chi_2)} = \lambda_{\chi_1}^{(1)} + \lambda_{\chi_2}^{(2)}$, and establishes
   containment in $\mathbb{Q}(\zeta_{|G_1||G_2|})^+$.
3. **Proposition 10.2** (`cartesianTensorAlgHom`,
   `cartesianTensorAlgHom_injective`, `finrank_spectralAlgebra_cartesian_le`,
   `erratum_prop_tensor_char_two_counterexample`, `finrank_spectralAlgebra_cartesian_eq_iff`):
   constructs the injective $K$-algebra embedding
   $\mathcal{A}_K(\mathrm{Cay}(G, S)) \hookrightarrow \mathcal{A}_K(\mathrm{Cay}(G_1, S_1))
   \otimes_K \mathcal{A}_K(\mathrm{Cay}(G_2, S_2))$, deduces $\dim \le d_1 d_2$, exhibits a
   characteristic-$2$ counterexample to the paper's unguarded equality-iff-distinct-sums claim,
   and proves the repaired equivalence under $\mathrm{char}(K) \nmid |G_1| |G_2|$.
4. **Example 10.3** (`example_C4_box_C6`): computes $\mathcal{A}_\mathbb{Q}(C_4 \,\square\, C_6)
   \simeq_a[\mathbb{Q}] \mathbb{Q}^9$ of dimension $9 < 3 \cdot 4$ and $512$ idempotents.

## Main declarations

- `Papers.arxiv_2609_09222.cartesianConnectionSet`,
  `Papers.arxiv_2609_09222.isSymmetricConnectionSet_cartesianConnectionSet`,
  `Papers.arxiv_2609_09222.cayleyCartesianIso`,
  `Papers.arxiv_2609_09222.adjMatrix_cartesianConnectionSet_eq_kroneckerMap`,
  `Papers.arxiv_2609_09222.adjMatrix_cartesianConnectionSet_eq_kronecker`.
- `Papers.arxiv_2609_09222.prodAddChar`, `Papers.arxiv_2609_09222.addCharProdEquiv`,
  `Papers.arxiv_2609_09222.charSum_cartesianConnectionSet`,
  `Papers.arxiv_2609_09222.charSum_cartesian_mem_maximalRealSubfield`.
- `Papers.arxiv_2609_09222.cartesianTensorAlgHom`,
  `Papers.arxiv_2609_09222.cartesianTensorAlgHom_injective`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_cartesian_le`,
  `Papers.arxiv_2609_09222.erratum_prop_tensor_char_two_counterexample`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_cartesian_eq_iff`.
- `Papers.arxiv_2609_09222.spectralAlgebraEquivFinOfEigenvaluesInRat`,
  `Papers.arxiv_2609_09222.zmod4_eigenvalues`, `Papers.arxiv_2609_09222.zmod6_eigenvalues`,
  `Papers.arxiv_2609_09222.example_C4_box_C6`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Section 10):
- Proposition 10.1: `prodAddChar`, `addCharProdEquiv`,
  `charSum_cartesianConnectionSet`, `charSum_cartesian_mem_maximalRealSubfield`.
- Proposition 10.2: `cartesianTensorAlgHom`,
  `cartesianTensorAlgHom_injective`, `finrank_spectralAlgebra_cartesian_le`,
  `finrank_spectralAlgebra_cartesian_eq_iff`.
- Example 10.3: `example_C4_box_C6`.

## Formalization notes

Proposition 10.2 asserts $\dim_K \mathcal{A}_K(\mathrm{Cay}(G_1 \times
G_2, S_1 \oplus S_2)) = d_1 d_2$ if and only if all pairwise sums $\lambda^{(1)} + \lambda^{(2)}$
of distinct eigenvalues in $\overline{K}$ are distinct, omitting the semisimplicity hypothesis
$\mathrm{char}(K) \nmid |G_1| |G_2|$. For $K = \mathbb{F}_2$,
$G_1 = G_2 = \mathbb{Z}/2\mathbb{Z}$, $S_1 = S_2 = \{1\}$, the unique Cayley eigenvalue in
$\overline{\mathbb{F}_2}$ is $1$, so all pairwise sums are vacuously distinct, yet $\dim = 2 \ne 4
= d_1 d_2$ (`erratum_prop_tensor_char_two_counterexample`). The repaired equivalence holds under
$\mathrm{char}(K) \nmid |G_1| |G_2|$ (`finrank_spectralAlgebra_cartesian_eq_iff`).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise TensorProduct
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Cartesian Connection Sets, Box Products, and Kronecker Adjacency Matrices -/

section CartesianGraph

/-- The Cartesian-product connection set $S_1 \oplus S_2 = (S_1 \times \{0\}) \cup (\{0\} \times
S_2) \subseteq G_1 \times G_2$. -/
def cartesianConnectionSet {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂) :
    Finset (G₁ × G₂) :=
  S₁.image (fun s₁ ↦ (s₁, 0)) ∪ S₂.image (fun s₂ ↦ (0, s₂))

/-- Definitional unfolding of `cartesianConnectionSet`. -/
lemma cartesianConnectionSet_def {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂) :
    cartesianConnectionSet S₁ S₂ =
      S₁.image (fun s₁ ↦ (s₁, 0)) ∪ S₂.image (fun s₂ ↦ (0, s₂)) := by
  unfold cartesianConnectionSet
  rfl

/-- Membership characterization for `cartesianConnectionSet`. -/
@[simp]
theorem mem_cartesianConnectionSet_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] {S₁ : Finset G₁} {S₂ : Finset G₂} {x : G₁ × G₂} :
    x ∈ cartesianConnectionSet S₁ S₂ ↔ (x.1 ∈ S₁ ∧ x.2 = 0) ∨ (x.1 = 0 ∧ x.2 ∈ S₂) := by
  rw [cartesianConnectionSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨s₁, hs₁, h⟩ | ⟨s₂, hs₂, h⟩)
    · left; cases h; exact ⟨hs₁, rfl⟩
    · right; cases h; exact ⟨rfl, hs₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · left; exact ⟨x.1, h₁, Prod.ext rfl h₂.symm⟩
    · right; exact ⟨x.2, h₂, Prod.ext h₁.symm rfl⟩

/-- The Cartesian connection set $S_1 \oplus S_2$ is symmetric whenever $S_1$ and $S_2$ are. -/
theorem isSymmetricConnectionSet_cartesianConnectionSet {G₁ G₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] [DecidableEq G₁] [DecidableEq G₂] {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : IsSymmetricConnectionSet (S₁ : Set G₁))
    (hS₂ : IsSymmetricConnectionSet (S₂ : Set G₂)) :
    IsSymmetricConnectionSet (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)) := by
  refine ⟨?_, Set.ext fun x ↦ ?_⟩
  · intro h0
    rw [Finset.mem_coe, mem_cartesianConnectionSet_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hS₁.1 h1
    · exact hS₂.1 h2
  · simp only [Set.mem_neg, Finset.mem_coe, mem_cartesianConnectionSet_iff, Prod.fst_neg,
      Prod.snd_neg, neg_eq_zero]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨Finset.mem_coe.mp (hS₁.neg_mem_iff.mp (Finset.mem_coe.mpr h1)), h2⟩
      · right; exact ⟨h1, Finset.mem_coe.mp (hS₂.neg_mem_iff.mp (Finset.mem_coe.mpr h2))⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨Finset.mem_coe.mp (hS₁.neg_mem_iff.mpr (Finset.mem_coe.mpr h1)), h2⟩
      · right; exact ⟨h1, Finset.mem_coe.mp (hS₂.neg_mem_iff.mpr (Finset.mem_coe.mpr h2))⟩

/-- Graph isomorphism between $\mathrm{Cay}(G_1 \times G_2, S_1 \oplus S_2)$ and the graph
Cartesian product $\mathrm{Cay}(G_1, S_1) \,\square\, \mathrm{Cay}(G_2, S_2)$. -/
def cayleyCartesianIso {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂) :
    SimpleGraph.Iso (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))
      ((addCayley (S₁ : Set G₁)).boxProd (addCayley (S₂ : Set G₂))) where
  toEquiv := Equiv.refl (G₁ × G₂)
  map_rel_iff' {x y} := by
    change ((addCayley (S₁ : Set G₁)).boxProd (addCayley (S₂ : Set G₂))).Adj x y ↔
      (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y
    rw [SimpleGraph.boxProd_adj, addCayley_adj, addCayley_adj, addCayley_adj]
    simp only [Finset.mem_coe, mem_cartesianConnectionSet_iff, Prod.fst_add, Prod.fst_neg,
      Prod.snd_add, Prod.snd_neg, ne_eq, Prod.ext_iff, not_and]
    constructor
    · rintro (⟨⟨hx₁, hmem₁⟩, hx₂⟩ | ⟨⟨hx₂, hmem₂⟩, hx₁⟩)
      · refine ⟨fun h ↦ (hx₁ h).elim, ?_⟩
        rcases hmem₁ with hmem | hmem
        · left; left; exact ⟨hmem, by simp [hx₂]⟩
        · right; left; exact ⟨hmem, by simp [hx₂]⟩
      · refine ⟨fun _ ↦ hx₂, ?_⟩
        rcases hmem₂ with hmem | hmem
        · left; right; exact ⟨by simp [hx₁], hmem⟩
        · right; right; exact ⟨by simp [hx₁], hmem⟩
    · rintro ⟨hne, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · have hx₂ : x.2 = y.2 := eq_of_neg_add_eq_zero h2
        left; exact ⟨⟨fun hx₁ ↦ hne hx₁ hx₂, Or.inl h1⟩, hx₂⟩
      · have hx₁ : x.1 = y.1 := eq_of_neg_add_eq_zero h1
        right; exact ⟨⟨fun hx₂ ↦ (hne hx₁ hx₂).elim, Or.inl h2⟩, hx₁⟩
      · have hx₂ : x.2 = y.2 := (eq_of_neg_add_eq_zero h2).symm
        left; exact ⟨⟨fun hx₁ ↦ hne hx₁ hx₂, Or.inr h1⟩, hx₂⟩
      · have hx₁ : x.1 = y.1 := (eq_of_neg_add_eq_zero h1).symm
        right; exact ⟨⟨fun hx₂ ↦ (hne hx₁ hx₂).elim, Or.inr h2⟩, hx₁⟩

@[simp]
theorem cayleyCartesianIso_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂) (x : G₁ × G₂) :
    cayleyCartesianIso S₁ S₂ x = x := by
  unfold cayleyCartesianIso
  rfl

@[simp]
theorem cayleyCartesianIso_symm_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂) (x : G₁ × G₂) :
    (cayleyCartesianIso S₁ S₂).symm x = x := by
  unfold cayleyCartesianIso
  rfl

/-- Entrywise Kronecker product decomposition of the adjacency matrix of
$\mathrm{Cay}(G_1 \times G_2, S_1 \oplus S_2)$: $A = A_1 \otimes I_2 + I_1 \otimes A_2$. -/
theorem adjMatrix_cartesianConnectionSet_eq_kroneckerMap {K G₁ G₂ : Type*} [CommRing K]
    [AddCommGroup G₁] [AddCommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).adjMatrix K =
      Matrix.kroneckerMap (· * ·) ((addCayley (S₁ : Set G₁)).adjMatrix K) 1 +
        Matrix.kroneckerMap (· * ·) 1 ((addCayley (S₂ : Set G₂)).adjMatrix K) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, adjMatrix_apply, Matrix.one_apply]
  have hadj : (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y ↔
      ((addCayley (S₁ : Set G₁)).Adj x.1 y.1 ∧ x.2 = y.2) ∨
        ((addCayley (S₂ : Set G₂)).Adj x.2 y.2 ∧ x.1 = y.1) := by
    rw [← SimpleGraph.boxProd_adj, ← (cayleyCartesianIso S₁ S₂).map_rel_iff]
    rfl
  by_cases h1 : (addCayley (S₁ : Set G₁)).Adj x.1 y.1
  · have hne1 : x.1 ≠ y.1 := (addCayley (S₁ : Set G₁)).ne_of_adj h1
    by_cases h2 : x.2 = y.2
    · have ha : (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y :=
        hadj.mpr (Or.inl ⟨h1, h2⟩)
      simp [ha, h1, h2, hne1]
    · have ha : ¬ (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y := by
        rw [hadj]
        rintro (⟨_, hx2⟩ | ⟨_, hx1⟩)
        · exact h2 hx2
        · exact hne1 hx1
      simp [ha, h1, h2, hne1]
  · by_cases h2 : (addCayley (S₂ : Set G₂)).Adj x.2 y.2
    · have hne2 : x.2 ≠ y.2 := (addCayley (S₂ : Set G₂)).ne_of_adj h2
      by_cases hx1 : x.1 = y.1
      · have ha : (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y :=
          hadj.mpr (Or.inr ⟨h2, hx1⟩)
        simp [ha, h2, hne2, hx1]
      · have ha : ¬ (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y := by
          rw [hadj]
          rintro (⟨ha1, _⟩ | ⟨_, h1'⟩)
          · exact h1 ha1
          · exact hx1 h1'
        simp [ha, h1, h2, hne2, hx1]
    · have ha : ¬ (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj x y := by
        rw [hadj]
        rintro (⟨ha1, _⟩ | ⟨ha2, _⟩)
        · exact h1 ha1
        · exact h2 ha2
      simp [ha, h1, h2]

/-- Algebraic Kronecker identity for the adjacency matrix of
$\mathrm{Cay}(G_1 \times G_2, S_1 \oplus S_2)$ via `Matrix.kroneckerAlgEquiv`. -/
theorem adjMatrix_cartesianConnectionSet_eq_kronecker {K G₁ G₂ : Type*} [CommRing K]
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).adjMatrix K =
      Matrix.kroneckerAlgEquiv G₁ G₂ K
        (((addCayley (S₁ : Set G₁)).adjMatrix K) ⊗ₜ[K] 1 +
          1 ⊗ₜ[K] ((addCayley (S₂ : Set G₂)).adjMatrix K)) := by
  rw [map_add, adjMatrix_cartesianConnectionSet_eq_kroneckerMap]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  · rw [Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]

end CartesianGraph

/-! ### Section 10.1: Proposition 10.1 (Eigenvalues of Cartesian Products) -/

section CartesianEigenvalues

/-- Product character $\chi_{(\chi_1, \chi_2)}(g_1, g_2) = \chi_1(g_1) \chi_2(g_2)$ on
$G_1 \times G_2$. -/
def prodAddChar {G₁ G₂ M : Type*} [AddMonoid G₁] [AddMonoid G₂] [CommMonoid M]
    (χ₁ : AddChar G₁ M) (χ₂ : AddChar G₂ M) : AddChar (G₁ × G₂) M where
  toFun g := χ₁ g.1 * χ₂ g.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    rw [mul_mul_mul_comm]

/-- Definitional unfolding of `prodAddChar`. -/
lemma prodAddChar_def {G₁ G₂ M : Type*} [AddMonoid G₁] [AddMonoid G₂] [CommMonoid M]
    (χ₁ : AddChar G₁ M) (χ₂ : AddChar G₂ M) :
    prodAddChar χ₁ χ₂ =
      { toFun := fun g ↦ χ₁ g.1 * χ₂ g.2
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b ↦ by
          simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
          rw [mul_mul_mul_comm] } := by
  unfold prodAddChar
  rfl

/-- Evaluation of `prodAddChar`. -/
@[simp]
theorem prodAddChar_apply {G₁ G₂ M : Type*} [AddMonoid G₁] [AddMonoid G₂] [CommMonoid M]
    (χ₁ : AddChar G₁ M) (χ₂ : AddChar G₂ M) (g : G₁ × G₂) :
    prodAddChar χ₁ χ₂ g = χ₁ g.1 * χ₂ g.2 := by
  unfold prodAddChar
  rfl

/-- Equivalence between pairs of characters on $G_1$ and $G_2$ and characters on
$G_1 \times G_2$. -/
def addCharProdEquiv {G₁ G₂ M : Type*} [AddMonoid G₁] [AddMonoid G₂] [CommMonoid M] :
    AddChar G₁ M × AddChar G₂ M ≃ AddChar (G₁ × G₂) M where
  toFun p := prodAddChar p.1 p.2
  invFun χ :=
    (χ.compAddMonoidHom (AddMonoidHom.inl G₁ G₂),
      χ.compAddMonoidHom (AddMonoidHom.inr G₁ G₂))
  left_inv p := by
    ext g
    · simp
    · simp
  right_inv χ := by
    ext g
    change χ (g.1, 0) * χ (0, g.2) = χ g
    rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero, zero_add]

@[simp]
theorem addCharProdEquiv_apply {G₁ G₂ M : Type*} [AddMonoid G₁] [AddMonoid G₂] [CommMonoid M]
    (p : AddChar G₁ M × AddChar G₂ M) :
    addCharProdEquiv p = prodAddChar p.1 p.2 := by
  unfold addCharProdEquiv
  rfl

@[simp]
theorem addCharProdEquiv_symm_apply {G₁ G₂ M : Type*} [AddMonoid G₁] [AddMonoid G₂] [CommMonoid M]
    (χ : AddChar (G₁ × G₂) M) :
    addCharProdEquiv.symm χ =
      (χ.compAddMonoidHom (AddMonoidHom.inl G₁ G₂),
        χ.compAddMonoidHom (AddMonoidHom.inr G₁ G₂)) := by
  unfold addCharProdEquiv
  rfl

/-- Proposition 10.1: for symmetric connection sets $S_1, S_2$,
the character sum of $S_1 \oplus S_2$ at $\chi_{(\chi_1, \chi_2)}$ splits as
$\lambda_{\chi_1}^{(1)} + \lambda_{\chi_2}^{(2)}$. -/
theorem charSum_cartesianConnectionSet {G₁ G₂ R : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] [CommSemiring R] {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : IsSymmetricConnectionSet (S₁ : Set G₁))
    (χ₁ : AddChar G₁ R) (χ₂ : AddChar G₂ R) :
    charSum (cartesianConnectionSet S₁ S₂) (prodAddChar χ₁ χ₂) =
      charSum S₁ χ₁ + charSum S₂ χ₂ := by
  have hdisj : Disjoint (S₁.image (fun s₁ ↦ (s₁, (0 : G₂))))
      (S₂.image (fun s₂ ↦ ((0 : G₁), s₂))) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    rcases Finset.mem_image.mp ha with ⟨s₁, hs₁, h1⟩
    rcases Finset.mem_image.mp hb with ⟨s₂, _, h2⟩
    have hs1_eq : s₁ = a := congrArg Prod.fst h1
    have ha_zero : a = 0 := congrArg Prod.fst h2.symm
    rw [hs1_eq, ha_zero] at hs₁
    exact hS₁.1 hs₁
  rw [charSum_def, cartesianConnectionSet_def, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ congrArg Prod.fst hab),
    Finset.sum_image (fun a _ b _ hab ↦ congrArg Prod.snd hab)]
  simp [charSum_def]

/-- Proposition 10.1: over $\mathbb{Q}(\zeta_N)$ with
$N = |G_1| |G_2|$, every eigenvalue $\lambda_\chi$ of $\mathrm{Cay}(G_1 \times G_2, S_1 \oplus
S_2)$ lies in the maximal real subfield $\mathbb{Q}(\zeta_N)^+$. -/
theorem charSum_cartesian_mem_maximalRealSubfield {G₁ G₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : IsSymmetricConnectionSet (S₁ : Set G₁))
    (hS₂ : IsSymmetricConnectionSet (S₂ : Set G₂))
    (χ : AddChar (G₁ × G₂) (CyclotomicField (Fintype.card (G₁ × G₂)) ℚ)) :
    charSum (cartesianConnectionSet S₁ S₂) χ ∈
      NumberField.maximalRealSubfield (CyclotomicField (Fintype.card (G₁ × G₂)) ℚ) :=
  charSum_mem_maximalRealSubfield (isSymmetricConnectionSet_cartesianConnectionSet hS₁ hS₂) χ

end CartesianEigenvalues

/-! ### Section 10.2: Proposition 10.2 (Tensor Product Comparison and Char-2 Erratum) -/

section TensorComparison

private noncomputable def tensorSpectralToMatrix (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj] :
    (spectralAlgebra K (addCayley (S₁ : Set G₁)) ⊗[K]
        spectralAlgebra K (addCayley (S₂ : Set G₂))) →ₐ[K]
      Matrix (G₁ × G₂) (G₁ × G₂) K :=
  (Matrix.kroneckerAlgEquiv G₁ G₂ K).toAlgHom.comp
    (Algebra.TensorProduct.map
      (spectralAlgebra K (addCayley (S₁ : Set G₁))).val
      (spectralAlgebra K (addCayley (S₂ : Set G₂))).val)

private lemma tensorSpectralToMatrix_injective (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj] :
    Function.Injective (tensorSpectralToMatrix K S₁ S₂) := by
  refine (Matrix.kroneckerAlgEquiv G₁ G₂ K).injective.comp ?_
  change Function.Injective
    (TensorProduct.map
      (spectralAlgebra K (addCayley (S₁ : Set G₁))).val.toLinearMap
      (spectralAlgebra K (addCayley (S₂ : Set G₂))).val.toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective

private noncomputable def cartesianTensorGen (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj] :
    spectralAlgebra K (addCayley (S₁ : Set G₁)) ⊗[K]
      spectralAlgebra K (addCayley (S₂ : Set G₂)) :=
  ⟨(addCayley (S₁ : Set G₁)).adjMatrix K,
      adjMatrix_mem_spectralAlgebra K (addCayley (S₁ : Set G₁))⟩ ⊗ₜ[K] 1 +
    1 ⊗ₜ[K] ⟨(addCayley (S₂ : Set G₂)).adjMatrix K,
      adjMatrix_mem_spectralAlgebra K (addCayley (S₂ : Set G₂))⟩

private lemma tensorSpectralToMatrix_cartesianTensorGen (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    tensorSpectralToMatrix K S₁ S₂ (cartesianTensorGen K S₁ S₂) =
      (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).adjMatrix K := by
  simp only [tensorSpectralToMatrix, cartesianTensorGen, AlgHom.coe_comp, Function.comp_apply,
    AlgEquiv.coe_toAlgHom, map_add, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
    OneMemClass.coe_one]
  exact (adjMatrix_cartesianConnectionSet_eq_kronecker S₁ S₂).symm

/-- Proposition 10.2: the canonical $K$-algebra homomorphism
$\iota : \mathcal{A}_K(\mathrm{Cay}(G_1 \times G_2, S_1 \oplus S_2)) \to
\mathcal{A}_K(\mathrm{Cay}(G_1, S_1)) \otimes_K \mathcal{A}_K(\mathrm{Cay}(G_2, S_2))$
sending $[A]$ to $[A_1] \otimes 1 + 1 \otimes [A_2]$. -/
noncomputable def cartesianTensorAlgHom (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    spectralAlgebra K (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))) →ₐ[K]
      (spectralAlgebra K (addCayley (S₁ : Set G₁)) ⊗[K]
        spectralAlgebra K (addCayley (S₂ : Set G₂))) :=
  (Ideal.Quotient.liftₐ
    (Ideal.span
      {minpoly K ((addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).adjMatrix K)})
    (Polynomial.aeval (cartesianTensorGen K S₁ S₂)) fun f hf ↦ by
      rw [Ideal.mem_span_singleton, minpoly.dvd_iff] at hf
      apply tensorSpectralToMatrix_injective K S₁ S₂
      rw [map_zero, ← Polynomial.aeval_algHom_apply,
        tensorSpectralToMatrix_cartesianTensorGen K S₁ S₂]
      exact hf).comp
    (spectralAlgebraEquivQuotientMinpoly K
      (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))).toAlgHom

private lemma cartesianTensorAlgHom_aeval (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj]
    (f : K[X]) :
    cartesianTensorAlgHom K S₁ S₂
        (aevalSpectralAlgebra K
          (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))) f) =
      Polynomial.aeval (cartesianTensorGen K S₁ S₂) f := by
  have hq :
      spectralAlgebraEquivQuotientMinpoly K
          (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))
          (aevalSpectralAlgebra K _ f) =
        Ideal.Quotient.mk _ f := by
    apply (spectralAlgebraEquivQuotientMinpoly K _).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    rfl
  unfold cartesianTensorAlgHom
  rw [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, hq]
  rfl

/-- `cartesianTensorAlgHom` maps the adjacency generator $[A]$ to $[A_1] \otimes 1 + 1 \otimes
[A_2]$. -/
@[simp]
theorem cartesianTensorAlgHom_adjMatrix (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    cartesianTensorAlgHom K S₁ S₂
        ⟨(addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).adjMatrix K,
          adjMatrix_mem_spectralAlgebra K _⟩ =
      ⟨(addCayley (S₁ : Set G₁)).adjMatrix K,
          adjMatrix_mem_spectralAlgebra K _⟩ ⊗ₜ[K] 1 +
        1 ⊗ₜ[K] ⟨(addCayley (S₂ : Set G₂)).adjMatrix K,
          adjMatrix_mem_spectralAlgebra K _⟩ := by
  have hgen :
      (⟨(addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).adjMatrix K,
          adjMatrix_mem_spectralAlgebra K _⟩ :
        spectralAlgebra K (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))) =
        aevalSpectralAlgebra K _ X := by
    ext i j
    simp
  rw [hgen, cartesianTensorAlgHom_aeval, Polynomial.aeval_X]
  rfl

/-- Proposition 10.2: `cartesianTensorAlgHom` is injective. -/
theorem cartesianTensorAlgHom_injective (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    Function.Injective (cartesianTensorAlgHom K S₁ S₂) := by
  have hcomp :
      (tensorSpectralToMatrix K S₁ S₂).comp (cartesianTensorAlgHom K S₁ S₂) =
        (spectralAlgebra K (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))).val := by
    refine AlgHom.ext fun y ↦ ?_
    obtain ⟨f, rfl⟩ := aevalSpectralAlgebra_surjective K _ y
    rw [AlgHom.coe_comp, Function.comp_apply, cartesianTensorAlgHom_aeval,
      ← Polynomial.aeval_algHom_apply (tensorSpectralToMatrix K S₁ S₂),
      tensorSpectralToMatrix_cartesianTensorGen, Subalgebra.coe_val,
      coe_aevalSpectralAlgebra_apply]
  intro y₁ y₂ hy
  apply Subtype.val_injective
  have h1 := congrArg (tensorSpectralToMatrix K S₁ S₂) hy
  have h2 := congrFun (congrArg DFunLike.coe hcomp) y₁
  have h3 := congrFun (congrArg DFunLike.coe hcomp) y₂
  exact h2.symm.trans (h1.trans h3)

/-- Proposition 10.2:
$\dim_K \mathcal{A}_K(\mathrm{Cay}(G_1 \times G_2, S_1 \oplus S_2)) \le
\dim_K \mathcal{A}_K(\mathrm{Cay}(G_1, S_1)) \cdot
\dim_K \mathcal{A}_K(\mathrm{Cay}(G_2, S_2))$. -/
theorem finrank_spectralAlgebra_cartesian_le (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] (S₁ : Finset G₁) (S₂ : Finset G₂)
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj] :
    Module.finrank K
        (spectralAlgebra K (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))) ≤
      Module.finrank K (spectralAlgebra K (addCayley (S₁ : Set G₁))) *
        Module.finrank K (spectralAlgebra K (addCayley (S₂ : Set G₂))) := by
  calc
    Module.finrank K
        (spectralAlgebra K (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))) ≤
      Module.finrank K
        (spectralAlgebra K (addCayley (S₁ : Set G₁)) ⊗[K]
          spectralAlgebra K (addCayley (S₂ : Set G₂))) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (cartesianTensorAlgHom K S₁ S₂).toLinearMap)
        (cartesianTensorAlgHom_injective K S₁ S₂)
    _ = Module.finrank K (spectralAlgebra K (addCayley (S₁ : Set G₁))) *
        Module.finrank K (spectralAlgebra K (addCayley (S₂ : Set G₂))) :=
      Module.finrank_tensorProduct

/-- **Source erratum 2** (`Spec_Clay.tex:781–784`): without the semisimplicity assumption
$\mathrm{char}(K) \nmid |G_1| |G_2|$, the equality criterion in Proposition 10.2 fails. Over
$K = \mathbb{F}_2$ with $G_1 = G_2 = \mathbb{Z}/2\mathbb{Z}$ and $S_1 = S_2 = \{1\}$, the
unique Cayley eigenvalue in $\overline{\mathbb{F}_2}$ is $1$, so all pairwise sums of distinct
eigenvalues are vacuously distinct, yet $\dim_{\mathbb{F}_2} \mathcal{A}_{\mathbb{F}_2}(Q_2) = 2
\ne 4 = 2 \cdot 2$. -/
theorem erratum_prop_tensor_char_two_counterexample :
    let S₁ : Finset (ZMod 2) := {(1 : ZMod 2)}
    let S₂ : Finset (ZMod 2) := {(1 : ZMod 2)}
    Function.Injective
        (fun p : cayleyEigenvalues (ZMod 2) (ZMod 2) S₁ ×
          cayleyEigenvalues (ZMod 2) (ZMod 2) S₂ ↦ p.1.1 + p.2.1) ∧
      Module.finrank (ZMod 2)
        (spectralAlgebra (ZMod 2)
          (addCayley (cartesianConnectionSet S₁ S₂ : Set (ZMod 2 × ZMod 2)))) = 2 ∧
      Module.finrank (ZMod 2) (spectralAlgebra (ZMod 2) (addCayley (S₁ : Set (ZMod 2)))) *
        Module.finrank (ZMod 2) (spectralAlgebra (ZMod 2) (addCayley (S₂ : Set (ZMod 2)))) =
        4 := by
  intro S₁ S₂
  have heig_single : ∀ x ∈ cayleyEigenvalues (ZMod 2) (ZMod 2) S₁,
      x = (1 : AlgebraicClosure (ZMod 2)) := by
    classical
    intro x hx
    obtain ⟨χ, rfl⟩ := (mem_cayleyEigenvalues_iff (ZMod 2) (ZMod 2) S₁ x).mp hx
    have hsq : (χ 1) ^ 2 = 1 := addChar_apply_pow_card_eq_one χ 1
    have hsub_sq : (χ 1 - 1) ^ 2 = 0 := by
      have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2,
          show (2 : ZMod 2) = 0 from rfl, map_zero]
      calc
        (χ 1 - 1) ^ 2 = (χ 1) ^ 2 - 2 * χ 1 + 1 := by ring
        _ = 1 - 0 * χ 1 + 1 := by rw [hsq, h2]
        _ = 2 := by ring
        _ = 0 := h2
    have hχ1 : χ 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
    simp [S₁, charSum_def, hχ1]
  refine ⟨?_, ?_, ?_⟩
  · classical
    rintro ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ _
    have h1 := (heig_single a₁ ha₁).trans (heig_single b₁ hb₁).symm
    have h2 := (heig_single a₂ ha₂).trans (heig_single b₂ hb₂).symm
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · set A : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) :=
      (addCayley (cartesianConnectionSet S₁ S₂ : Set (ZMod 2 × ZMod 2))).adjMatrix (ZMod 2)
    have hA_ne0 : A ≠ 0 := by
      intro h0
      have h01 := congrFun (congrFun h0 (0, 0)) (1, 0)
      simp only [A, adjMatrix_apply, Matrix.zero_apply] at h01
      have hadj : (addCayley (cartesianConnectionSet S₁ S₂ : Set (ZMod 2 × ZMod 2))).Adj
          (0, 0) (1, 0) := by
        rw [addCayley_adj]
        refine ⟨by decide, Or.inl ?_⟩
        simp [S₁]
      simp [hadj] at h01
    have hA_sq : A ^ 2 = 0 := by
      have hsum2 : ∀ f : ZMod 2 → ZMod 2, ∑ x : ZMod 2, f x = f 0 + f 1 := by
        intro f
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
      ext i j
      rw [sq, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hsum2]
      simp only [A, adjMatrix_apply, addCayley_adj, Finset.mem_coe,
        mem_cartesianConnectionSet_iff]
      fin_cases i <;> fin_cases j <;> decide
    have hmin_eq : minpoly (ZMod 2) A = X ^ 2 := by
      have hdvd : minpoly (ZMod 2) A ∣ X ^ 2 := minpoly.dvd (ZMod 2) A (by simp [hA_sq])
      have hdeg_ge : 2 ≤ (minpoly (ZMod 2) A).natDegree := by
        by_contra hlt
        push Not at hlt
        have hm1 : (minpoly (ZMod 2) A).natDegree = 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt)
            (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod 2) A))
        have hmin_lin : minpoly (ZMod 2) A = X + C ((minpoly (ZMod 2) A).coeff 0) := by
          have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hm1)
          have hlead : (minpoly (ZMod 2) A).coeff 1 = 1 := by
            have hl :=
              (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ZMod 2) A)).leadingCoeff
            rwa [Polynomial.leadingCoeff, hm1] at hl
          rw [hlead, C_1, one_mul] at hlin
          exact hlin
        have haev := minpoly.aeval (ZMod 2) A
        rw [hmin_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one] at haev
        have hA_eq : A = -(((minpoly (ZMod 2) A).coeff 0) • (1 : Matrix _ _ (ZMod 2))) :=
          eq_neg_of_add_eq_zero_left haev
        have h00 := congrFun (congrFun hA_eq (0, 0)) (0, 0)
        have hA00 : A (0, 0) (0, 0) = 0 := by simp [A, adjMatrix_apply]
        rw [hA00, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, eq_comm, neg_eq_zero] at h00
        rw [h00, zero_smul, neg_zero] at hA_eq
        exact hA_ne0 hA_eq
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ZMod 2) A)) (Polynomial.monic_X_pow 2)
        hdvd (by rw [Polynomial.natDegree_X_pow]; exact hdeg_ge)).symm
    rw [finrank_spectralAlgebra_eq_natDegree_minpoly (ZMod 2) _, hmin_eq]
    exact Polynomial.natDegree_X_pow 2
  · have hdim1 :
        Module.finrank (ZMod 2)
          (spectralAlgebra (ZMod 2) (addCayley (S₁ : Set (ZMod 2)))) = 2 := by
      set A₁ : Matrix (ZMod 2) (ZMod 2) (ZMod 2) :=
        (addCayley (S₁ : Set (ZMod 2))).adjMatrix (ZMod 2)
      have hA1_ne0 : A₁ ≠ 0 := by
        intro h0
        have h01 := congrFun (congrFun h0 0) 1
        have hadj : (addCayley (S₁ : Set (ZMod 2))).Adj 0 1 := by
          rw [addCayley_adj]
          exact ⟨by decide, Or.inl (by simp [S₁])⟩
        simp [A₁, adjMatrix_apply, hadj] at h01
      have hA1_sq : A₁ ^ 2 = 1 := by
        have hsum2 : ∀ f : ZMod 2 → ZMod 2, ∑ x : ZMod 2, f x = f 0 + f 1 := by
          intro f
          have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide)]
        ext i j
        rw [sq, Matrix.mul_apply, hsum2]
        simp only [A₁, adjMatrix_apply, addCayley_adj, Finset.mem_coe, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> decide
      have hdeg_le : (minpoly (ZMod 2) A₁).natDegree ≤ 2 := by
        have hdvd : minpoly (ZMod 2) A₁ ∣ X ^ 2 - 1 :=
          minpoly.dvd (ZMod 2) A₁ (by simp [hA1_sq])
        exact (Polynomial.natDegree_le_of_dvd hdvd
          (Polynomial.X_pow_sub_C_ne_zero (by decide) 1)).trans (by compute_degree!)
      have hdeg_ge : 2 ≤ (minpoly (ZMod 2) A₁).natDegree := by
        by_contra hlt
        push Not at hlt
        have hm1 : (minpoly (ZMod 2) A₁).natDegree = 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt)
            (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod 2) A₁))
        have hmin_lin : minpoly (ZMod 2) A₁ = X + C ((minpoly (ZMod 2) A₁).coeff 0) := by
          have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hm1)
          have hlead : (minpoly (ZMod 2) A₁).coeff 1 = 1 := by
            have hl :=
              (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ZMod 2) A₁)).leadingCoeff
            rwa [Polynomial.leadingCoeff, hm1] at hl
          rw [hlead, C_1, one_mul] at hlin
          exact hlin
        have haev := minpoly.aeval (ZMod 2) A₁
        rw [hmin_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one] at haev
        have hA_eq : A₁ = -(((minpoly (ZMod 2) A₁).coeff 0) • (1 : Matrix _ _ (ZMod 2))) :=
          eq_neg_of_add_eq_zero_left haev
        have h00 := congrFun (congrFun hA_eq 0) 0
        have hA00 : A₁ 0 0 = 0 := by simp [A₁, adjMatrix_apply]
        rw [hA00, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, eq_comm, neg_eq_zero] at h00
        rw [h00, zero_smul, neg_zero] at hA_eq
        exact hA1_ne0 hA_eq
      rw [finrank_spectralAlgebra_eq_natDegree_minpoly (ZMod 2) _]
      change (minpoly (ZMod 2) A₁).natDegree = 2
      omega
    rw [hdim1]

/-- Repaired Proposition 10.2: assuming the semisimplicity hypothesis
$\mathrm{char}(K) \nmid |G_1| |G_2|$, equality $\dim_K \mathcal{A}_K(\mathrm{Cay}(G_1 \times
G_2, S_1 \oplus S_2)) = d_1 d_2$ holds if and only if all pairwise sums $\lambda^{(1)} +
\lambda^{(2)}$ of distinct eigenvalues of $\mathrm{Cay}(G_1, S_1)$ and $\mathrm{Cay}(G_2, S_2)$
in $\overline{K}$ are distinct. -/
theorem finrank_spectralAlgebra_cartesian_eq_iff (K : Type*) [Field K] {G₁ G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : IsSymmetricConnectionSet (S₁ : Set G₁))
    (hS₂ : IsSymmetricConnectionSet (S₂ : Set G₂))
    [DecidableRel (addCayley (S₁ : Set G₁)).Adj]
    [DecidableRel (addCayley (S₂ : Set G₂)).Adj]
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G₁ * Fintype.card G₂)) :
    Module.finrank K
        (spectralAlgebra K (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂)))) =
      Module.finrank K (spectralAlgebra K (addCayley (S₁ : Set G₁))) *
        Module.finrank K (spectralAlgebra K (addCayley (S₂ : Set G₂))) ↔
      Function.Injective
        (fun p : cayleyEigenvalues K G₁ S₁ × cayleyEigenvalues K G₂ S₂ ↦ p.1.1 + p.2.1) := by
  classical
  have hchar1 : ¬ (ringChar K ∣ Fintype.card G₁) := fun h ↦
    hchar (dvd_mul_of_dvd_left h (Fintype.card G₂))
  have hchar2 : ¬ (ringChar K ∣ Fintype.card G₂) := fun h ↦
    hchar (dvd_mul_of_dvd_right h (Fintype.card G₁))
  have hchar12 : ¬ (ringChar K ∣ Fintype.card (G₁ × G₂)) := by
    simpa [Fintype.card_prod] using hchar
  have hS12 := isSymmetricConnectionSet_cartesianConnectionSet hS₁ hS₂
  rw [finrank_spectralAlgebra_eq_card_eigenvalues K hS12 hchar12,
    finrank_spectralAlgebra_eq_card_eigenvalues K hS₁ hchar1,
    finrank_spectralAlgebra_eq_card_eigenvalues K hS₂ hchar2]
  let f : cayleyEigenvalues K G₁ S₁ × cayleyEigenvalues K G₂ S₂ → AlgebraicClosure K :=
    fun p ↦ p.1.1 + p.2.1
  have himg :
      Finset.univ.image f = cayleyEigenvalues K (G₁ × G₂) (cartesianConnectionSet S₁ S₂) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_cayleyEigenvalues_iff, f]
    constructor
    · rintro ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, rfl⟩
      obtain ⟨χ₁, rfl⟩ := (mem_cayleyEigenvalues_iff K G₁ S₁ x₁).mp hx₁
      obtain ⟨χ₂, rfl⟩ := (mem_cayleyEigenvalues_iff K G₂ S₂ x₂).mp hx₂
      exact ⟨prodAddChar χ₁ χ₂, charSum_cartesianConnectionSet hS₁ χ₁ χ₂⟩
    · rintro ⟨χ, rfl⟩
      let p := addCharProdEquiv.symm χ
      have hp : prodAddChar p.1 p.2 = χ := addCharProdEquiv.apply_symm_apply χ
      refine ⟨⟨⟨charSum S₁ p.1, (mem_cayleyEigenvalues_iff K G₁ S₁ _).mpr ⟨p.1, rfl⟩⟩,
        ⟨charSum S₂ p.2, (mem_cayleyEigenvalues_iff K G₂ S₂ _).mpr ⟨p.2, rfl⟩⟩⟩, ?_⟩
      dsimp only
      rw [← charSum_cartesianConnectionSet hS₁ p.1 p.2, hp]
  rw [← himg, ← Fintype.card_coe (cayleyEigenvalues K G₁ S₁),
    ← Fintype.card_coe (cayleyEigenvalues K G₂ S₂), ← Fintype.card_prod,
    ← Finset.card_univ (α := cayleyEigenvalues K G₁ S₁ × cayleyEigenvalues K G₂ S₂),
    Finset.card_image_iff]
  exact ⟨fun h x y hxy ↦ h (Finset.mem_univ x) (Finset.mem_univ y) hxy,
    fun h x _ y _ hxy ↦ h hxy⟩

end TensorComparison

/-! ### Section 10.3: Example ($C_4 \,\square\, C_6$) -/

section ExampleC4BoxC6

/-- If all `m` distinct Cayley eigenvalues of `Cay(G, S)` lie in `ℚ`, then
`spectralAlgebra ℚ (addCayley (S : Set G))` is isomorphic to `Fin m → ℚ`, has dimension `m`,
and has `2 ^ m` idempotents. -/
theorem spectralAlgebraEquivFinOfEigenvaluesInRat {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] {m : ℕ}
    (hrat : ∀ x ∈ cayleyEigenvalues ℚ G S, ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x)
    (hcard : (cayleyEigenvalues ℚ G S).card = m) :
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (Fin m → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = m ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set G)) // IsIdempotentElem e}],
        @Fintype.card _ instF = 2 ^ m) := by
  classical
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card G) := by
    rw [ringChar.eq_zero]
    exact fun h ↦ Fintype.card_ne_zero (zero_dvd_iff.mp h)
  have horb_singleton : ∀ 𝒪 ∈ orbitPartition ℚ G S, ∃ x : AlgebraicClosure ℚ,
      𝒪 = {x} ∧ ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x := by
    intro 𝒪 h𝒪
    obtain ⟨x, hx, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
    obtain ⟨q, hq⟩ := hrat x hx
    refine ⟨x, ?_, q, hq⟩
    ext y
    rw [mem_galoisOrbit_iff_exists_algEquiv, Finset.mem_singleton]
    constructor
    · rintro ⟨σ, rfl⟩
      rw [← hq, AlgEquiv.commutes]
    · rintro rfl
      exact ⟨AlgEquiv.refl, rfl⟩
  have hpart_card : (orbitPartition ℚ G S).card = m := by
    have hbi : (orbitPartition ℚ G S).biUnion id = cayleyEigenvalues ℚ G S := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, mem_orbitPartition_iff]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
        obtain ⟨σ, hσ⟩ := (mem_galoisOrbit_iff_exists_algEquiv ℚ y x).mp hx
        obtain ⟨q, hq⟩ := hrat y hy
        have hxy : x = y := by
          rw [← hσ, ← hq, AlgEquiv.commutes, hq]
        exact hxy ▸ hy
      · intro hx
        exact ⟨galoisOrbit ℚ x, ⟨x, hx, rfl⟩, self_mem_galoisOrbit ℚ x⟩
    have hcard_sum : (cayleyEigenvalues ℚ G S).card = ∑ 𝒪 ∈ orbitPartition ℚ G S, 𝒪.card := by
      rw [← hbi, Finset.card_biUnion (t := id)
        fun 𝒪 h𝒪 𝒪' h𝒪' hne ↦ disjoint_of_mem_orbitPartition h𝒪 h𝒪' hne]
      rfl
    have hones : ∑ 𝒪 ∈ orbitPartition ℚ G S, 𝒪.card = ∑ _𝒪 ∈ orbitPartition ℚ G S, 1 := by
      refine Finset.sum_congr rfl fun 𝒪 h𝒪 ↦ ?_
      obtain ⟨x, hx_eq, _⟩ := horb_singleton 𝒪 h𝒪
      rw [hx_eq, Finset.card_singleton]
    rw [hcard_sum, hones, Finset.sum_const, smul_eq_mul, mul_one] at hcard
    exact hcard
  have hquot_rat : ∀ 𝒪 : orbitPartition ℚ G S,
      Nonempty ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ] ℚ) := by
    intro 𝒪
    obtain ⟨x, hx_eq, q, hq⟩ := horb_singleton 𝒪.1 𝒪.2
    have hx_mem : x ∈ 𝒪.1 := hx_eq ▸ Finset.mem_singleton_self x
    have hmin : orbitMinpoly ℚ G S 𝒪.1 = X - C q := by
      rw [orbitMinpoly_eq_minpoly_of_mem 𝒪.2 hx_mem, ← hq]
      change minpoly ℚ (Algebra.ofId ℚ (AlgebraicClosure ℚ) q) = X - C q
      rw [minpoly.algHom_eq (Algebra.ofId ℚ (AlgebraicClosure ℚ))
        (RingHom.injective (algebraMap ℚ (AlgebraicClosure ℚ))) q]
      exact (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C q) (by simp)
        (Polynomial.monic_X_sub_C q)).symm
    refine ⟨AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) (Polynomial.aeval q)
        fun f hf ↦ by
          rw [Ideal.mem_span_singleton, hmin] at hf
          obtain ⟨g, rfl⟩ := hf
          simp)
      ⟨by
        rw [injective_iff_map_eq_zero]
        intro u hu
        induction u using Submodule.Quotient.induction_on with
        | H f =>
          simp only [Ideal.Quotient.liftₐ_apply, Submodule.Quotient.mk_eq_zero] at hu ⊢
          rw [Ideal.mem_span_singleton, hmin]
          exact Polynomial.dvd_iff_isRoot.mpr
            (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
              using hu),
       fun c ↦ ⟨Ideal.Quotient.mk _ (C c), by simp⟩⟩⟩
  have hpi_equiv : Nonempty ((∀ 𝒪 : orbitPartition ℚ G S,
      ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ] (Fin m → ℚ)) := by
    let e_each : ∀ 𝒪 : orbitPartition ℚ G S,
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ] ℚ :=
      fun 𝒪 ↦ (hquot_rat 𝒪).some
    let e_fin : orbitPartition ℚ G S ≃ Fin m :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpart_card])
    exact ⟨(AlgEquiv.piCongrRight e_each).trans (AlgEquiv.piCongrLeft' ℚ (fun _ ↦ ℚ) e_fin)⟩
  refine ⟨⟨(spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar).trans hpi_equiv.some⟩, ?_, ?_⟩
  · rw [finrank_spectralAlgebra_eq_card_eigenvalues ℚ hS hchar, hcard]
  · intro instF
    rw [card_isIdempotentElem_spectralAlgebra ℚ hS hchar, hpart_card]

private lemma exists_isPrimitiveRoot_algClosure (n : ℕ) (hn : 0 < n) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n _),
      Polynomial.natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n (AlgebraicClosure ℚ)) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hn).mp hζ⟩

/-- Explicit eigenvalues `{2, 0, -2}` of `C_4 = Cay(ZMod 4, {1, -1})`. -/
theorem zmod4_eigenvalues (x : AlgebraicClosure ℚ) :
    x ∈ cayleyEigenvalues ℚ (ZMod 4) {(1 : ZMod 4), -1} ↔ x = 2 ∨ x = 0 ∨ x = -2 := by
  have h1ne : (1 : ZMod 4) ≠ -1 := by decide
  rw [mem_cayleyEigenvalues_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    rw [charSum_def, Finset.sum_pair h1ne]
    have hneg : χ (-1) = (χ 1)⁻¹ := by
      have hmul : χ 1 * χ (-1) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    have hpow4 : (χ 1) ^ 4 = 1 := addChar_apply_pow_card_eq_one χ 1
    have hfac : ((χ 1 - 1) * (χ 1 + 1)) * ((χ 1) ^ 2 + 1) = 0 := by
      calc
        ((χ 1 - 1) * (χ 1 + 1)) * ((χ 1) ^ 2 + 1) = (χ 1) ^ 4 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hpow4
    rw [hneg]
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; have h := sub_eq_zero.mp h1; rw [h]; norm_num
      · right; right; have h := add_eq_zero_iff_eq_neg.mp h2; rw [h]; norm_num
    · right; left
      have hsq : (χ 1) ^ 2 = -1 := add_eq_zero_iff_eq_neg.mp h3
      have hinv : (χ 1)⁻¹ = -(χ 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [mul_neg, ← sq, hsq, neg_neg]
      rw [hinv, add_neg_cancel]
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, ?_⟩
      simp [charSum_def, Finset.sum_pair h1ne]; norm_num
    · obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure 4 (by decide)
      have hζ2 : ζ ^ 2 = -1 := by
        have hmul : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
          calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
        · exact add_eq_zero_iff_eq_neg.mp h2
      let χ : AddChar (ZMod 4) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ ζ ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 4) hζ.pow_eq_one, pow_add] }
      refine ⟨χ, ?_⟩
      rw [charSum_def, Finset.sum_pair h1ne]
      have hχ1 : χ 1 = ζ := by simp [χ, show (1 : ZMod 4).val = 1 from rfl]
      have hχn1 : χ (-1) = ζ⁻¹ := by
        refine (inv_eq_of_mul_eq_one_right ?_).symm
        rw [← hχ1, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      have hinv : ζ⁻¹ = -ζ := by
        apply inv_eq_of_mul_eq_one_right
        rw [mul_neg, ← sq, hζ2, neg_neg]
      rw [hχ1, hχn1, hinv, add_neg_cancel]
    · let χ : AddChar (ZMod 4) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ (-1 : AlgebraicClosure ℚ) ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            have h4 : (-1 : AlgebraicClosure ℚ) ^ 4 = 1 := by norm_num
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 4) h4, pow_add] }
      refine ⟨χ, ?_⟩
      rw [charSum_def, Finset.sum_pair h1ne]
      have hχ1 : χ 1 = -1 := by simp [χ, show (1 : ZMod 4).val = 1 from rfl]
      have hχn1 : χ (-1) = -1 := by simp [χ, show (-1 : ZMod 4).val = 3 from rfl]; norm_num
      rw [hχ1, hχn1]; norm_num

/-- Explicit eigenvalues `{2, 1, -1, -2}` of `C_6 = Cay(ZMod 6, {1, -1})`. -/
theorem zmod6_eigenvalues (x : AlgebraicClosure ℚ) :
    x ∈ cayleyEigenvalues ℚ (ZMod 6) {(1 : ZMod 6), -1} ↔
      x = 2 ∨ x = 1 ∨ x = -1 ∨ x = -2 := by
  have h1ne : (1 : ZMod 6) ≠ -1 := by decide
  rw [mem_cayleyEigenvalues_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    rw [charSum_def, Finset.sum_pair h1ne]
    have hneg : χ (-1) = (χ 1)⁻¹ := by
      have hmul : χ 1 * χ (-1) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    have hpow6 : (χ 1) ^ 6 = 1 := addChar_apply_pow_card_eq_one χ 1
    have hfac :
        (χ 1 - 1) * (χ 1 + 1) * ((χ 1) ^ 2 - χ 1 + 1) * ((χ 1) ^ 2 + χ 1 + 1) = 0 := by
      calc
        _ = (χ 1) ^ 6 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hpow6
    rw [hneg]
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; have h := sub_eq_zero.mp h1; rw [h]; norm_num
        · right; right; right; have h := add_eq_zero_iff_eq_neg.mp h2; rw [h]; norm_num
      · right; left
        have hinv : (χ 1)⁻¹ = 1 - χ 1 := by
          apply inv_eq_of_mul_eq_one_right
          linear_combination -h3
        rw [hinv]; ring
    · right; right; left
      have hinv : (χ 1)⁻¹ = -(1 + χ 1) := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination -h4
      rw [hinv]; ring
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, ?_⟩
      simp [charSum_def, Finset.sum_pair h1ne]; norm_num
    · obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_algClosure 6 (by decide)
      have hη3 : η ^ 3 = -1 := by
        have hmul : (η ^ 3 - 1) * (η ^ 3 + 1) = 0 := by
          calc (η ^ 3 - 1) * (η ^ 3 + 1) = η ^ 6 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hη.pow_eq_one
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) (hη.pow_ne_one_of_pos_of_lt (by decide) (by decide))
        · exact add_eq_zero_iff_eq_neg.mp h2
      have hη_ne_neg1 : η + 1 ≠ 0 := by
        intro h0
        have h1 := add_eq_zero_iff_eq_neg.mp h0
        have hsq : η ^ 2 = 1 := by rw [h1]; norm_num
        exact hη.pow_ne_one_of_pos_of_lt (by decide) (by decide) hsq
      have hη_quad : η ^ 2 - η + 1 = 0 := by
        have hmul : (η + 1) * (η ^ 2 - η + 1) = 0 := by
          calc (η + 1) * (η ^ 2 - η + 1) = η ^ 3 + 1 := by ring
            _ = 0 := by rw [hη3, neg_add_cancel]
        exact (mul_eq_zero.mp hmul).resolve_left hη_ne_neg1
      let χ : AddChar (ZMod 6) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ η ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 6) hη.pow_eq_one, pow_add] }
      refine ⟨χ, ?_⟩
      rw [charSum_def, Finset.sum_pair h1ne]
      have hχ1 : χ 1 = η := by simp [χ, show (1 : ZMod 6).val = 1 from rfl]
      have hχn1 : χ (-1) = η⁻¹ := by
        refine (inv_eq_of_mul_eq_one_right ?_).symm
        rw [← hχ1, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      have hinv : η⁻¹ = 1 - η := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination -hη_quad
      rw [hχ1, hχn1, hinv]; ring
    · obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_algClosure 3 (by decide)
      have hη_ne1 : η - 1 ≠ 0 := sub_ne_zero.mpr (hη.ne_one (by decide))
      have hη_quad : η ^ 2 + η + 1 = 0 := by
        have hmul : (η - 1) * (η ^ 2 + η + 1) = 0 := by
          calc (η - 1) * (η ^ 2 + η + 1) = η ^ 3 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hη.pow_eq_one
        exact (mul_eq_zero.mp hmul).resolve_left hη_ne1
      have hη6 : η ^ 6 = 1 := by
        calc η ^ 6 = (η ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hη.pow_eq_one]; norm_num
      let χ : AddChar (ZMod 6) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ η ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 6) hη6, pow_add] }
      refine ⟨χ, ?_⟩
      rw [charSum_def, Finset.sum_pair h1ne]
      have hχ1 : χ 1 = η := by simp [χ, show (1 : ZMod 6).val = 1 from rfl]
      have hχn1 : χ (-1) = η⁻¹ := by
        refine (inv_eq_of_mul_eq_one_right ?_).symm
        rw [← hχ1, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      have hinv : η⁻¹ = -(1 + η) := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination -hη_quad
      rw [hχ1, hχn1, hinv]; ring
    · let χ : AddChar (ZMod 6) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ (-1 : AlgebraicClosure ℚ) ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            have h6 : (-1 : AlgebraicClosure ℚ) ^ 6 = 1 := by norm_num
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 6) h6, pow_add] }
      refine ⟨χ, ?_⟩
      rw [charSum_def, Finset.sum_pair h1ne]
      have hχ1 : χ 1 = -1 := by simp [χ, show (1 : ZMod 6).val = 1 from rfl]
      have hχn1 : χ (-1) = -1 := by simp [χ, show (-1 : ZMod 6).val = 5 from rfl]; norm_num
      rw [hχ1, hχn1]; norm_num

private lemma isSymmetricConnectionSet_of_finset {G : Type*} [AddCommGroup G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) :
    IsSymmetricConnectionSet (S : Set G) :=
  ⟨h0, Set.ext fun x ↦ ⟨fun hx ↦ by simpa using hneg (-x) hx,
    fun hx ↦ by simpa [Set.mem_neg] using hneg x hx⟩⟩

/-- Example 10.3 (`Spec_Clay.tex:800–806`):
$\mathcal{A}_\mathbb{Q}(C_4) \simeq_a[\mathbb{Q}] \mathbb{Q}^3$ (dimension $3$),
$\mathcal{A}_\mathbb{Q}(C_6) \simeq_a[\mathbb{Q}] \mathbb{Q}^4$ (dimension $4$), and
$\mathcal{A}_\mathbb{Q}(C_4 \,\square\, C_6) \simeq_a[\mathbb{Q}] \mathbb{Q}^9$ has dimension
$9 < 3 \cdot 4 = 12$ and $512$ idempotents. -/
theorem example_C4_box_C6 :
    let S₄ : Finset (ZMod 4) := {(1 : ZMod 4), -1}
    let S₆ : Finset (ZMod 6) := {(1 : ZMod 6), -1}
    let S := cartesianConnectionSet S₄ S₆
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₄ : Set (ZMod 4)))) = 3 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₆ : Set (ZMod 6)))) = 4 ∧
      Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 6))) ≃ₐ[ℚ] (Fin 9 → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 6)))) = 9 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 6)))) <
        Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₄ : Set (ZMod 4)))) *
          Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₆ : Set (ZMod 6)))) ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 6))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 512) := by
  intro S₄ S₆ S
  have hS₄ : IsSymmetricConnectionSet (S₄ : Set (ZMod 4)) :=
    isSymmetricConnectionSet_of_finset S₄ (by decide) (by decide)
  have hS₆ : IsSymmetricConnectionSet (S₆ : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S₆ (by decide) (by decide)
  have hS : IsSymmetricConnectionSet (S : Set (ZMod 4 × ZMod 6)) :=
    isSymmetricConnectionSet_cartesianConnectionSet hS₄ hS₆
  have hchar4 : ¬ (ringChar ℚ ∣ Fintype.card (ZMod 4)) := by
    rw [ringChar.eq_zero, ZMod.card]; decide
  have hchar6 : ¬ (ringChar ℚ ∣ Fintype.card (ZMod 6)) := by
    rw [ringChar.eq_zero, ZMod.card]; decide
  classical
  have heig4 : cayleyEigenvalues ℚ (ZMod 4) S₄ = {(2 : AlgebraicClosure ℚ), 0, -2} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact zmod4_eigenvalues x
  have heig6 : cayleyEigenvalues ℚ (ZMod 6) S₆ = {(2 : AlgebraicClosure ℚ), 1, -1, -2} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact zmod6_eigenvalues x
  have hcard4 : (cayleyEigenvalues ℚ (ZMod 4) S₄).card = 3 := by
    rw [heig4]
    have h20 : (2 : AlgebraicClosure ℚ) ∉ ({0, -2} : Finset (AlgebraicClosure ℚ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> norm_num at h
    have h0n2 : (0 : AlgebraicClosure ℚ) ∉ ({-2} : Finset (AlgebraicClosure ℚ)) := by
      simp only [Finset.mem_singleton]
      intro h; norm_num at h
    rw [Finset.card_insert_of_notMem h20, Finset.card_insert_of_notMem h0n2,
      Finset.card_singleton]
  have hcard6 : (cayleyEigenvalues ℚ (ZMod 6) S₆).card = 4 := by
    rw [heig6]
    have h2 : (2 : AlgebraicClosure ℚ) ∉ ({1, -1, -2} : Finset (AlgebraicClosure ℚ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> norm_num at h
    have h1 : (1 : AlgebraicClosure ℚ) ∉ ({-1, -2} : Finset (AlgebraicClosure ℚ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> norm_num at h
    have hn1 : (-1 : AlgebraicClosure ℚ) ∉ ({-2} : Finset (AlgebraicClosure ℚ)) := by
      simp only [Finset.mem_singleton]
      intro h; norm_num at h
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem hn1, Finset.card_singleton]
  have hdim4 : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₄ : Set (ZMod 4)))) = 3 := by
    rw [finrank_spectralAlgebra_eq_card_eigenvalues ℚ hS₄ hchar4, hcard4]
  have hdim6 : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₆ : Set (ZMod 6)))) = 4 := by
    rw [finrank_spectralAlgebra_eq_card_eigenvalues ℚ hS₆ hchar6, hcard6]
  let i : ℚ → AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  let vals : Finset ℤ := {-4, -3, -2, -1, 0, 1, 2, 3, 4}
  have heigS : cayleyEigenvalues ℚ (ZMod 4 × ZMod 6) S =
      vals.image (fun k : ℤ ↦ i (k : ℚ)) := by
    ext y
    simp only [mem_cayleyEigenvalues_iff, Finset.mem_image]
    constructor
    · rintro ⟨χ, rfl⟩
      let p := addCharProdEquiv.symm χ
      have hp : prodAddChar p.1 p.2 = χ := addCharProdEquiv.apply_symm_apply χ
      rw [← hp, charSum_cartesianConnectionSet hS₄ p.1 p.2]
      have h1 := (zmod4_eigenvalues (charSum S₄ p.1)).mp
        ((mem_cayleyEigenvalues_iff ℚ (ZMod 4) S₄ _).mpr ⟨p.1, rfl⟩)
      have h2 := (zmod6_eigenvalues (charSum S₆ p.2)).mp
        ((mem_cayleyEigenvalues_iff ℚ (ZMod 6) S₆ _).mpr ⟨p.2, rfl⟩)
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> rw [h1, h2]
      · exact ⟨4, by decide, by simp [i]; norm_num⟩
      · exact ⟨3, by decide, by simp [i]; norm_num⟩
      · exact ⟨1, by decide, by simp [i]; norm_num⟩
      · exact ⟨0, by decide, by simp [i]⟩
      · exact ⟨2, by decide, by simp [i]⟩
      · exact ⟨1, by decide, by simp [i]⟩
      · exact ⟨-1, by decide, by simp [i]⟩
      · exact ⟨-2, by decide, by simp [i]⟩
      · exact ⟨0, by decide, by simp [i]⟩
      · exact ⟨-1, by decide, by simp [i]; norm_num⟩
      · exact ⟨-3, by decide, by simp [i]; norm_num⟩
      · exact ⟨-4, by decide, by simp [i]; norm_num⟩
    · rintro ⟨k, hk, rfl⟩
      have hpair : ∃ a : AlgebraicClosure ℚ, (a = 2 ∨ a = 0 ∨ a = -2) ∧
          ∃ b : AlgebraicClosure ℚ, (b = 2 ∨ b = 1 ∨ b = -1 ∨ b = -2) ∧ a + b = i (k : ℚ) := by
        simp only [vals, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨-2, Or.inr (Or.inr rfl), -2, Or.inr (Or.inr (Or.inr rfl)),
            by simp [i]; norm_num⟩
        · exact ⟨-2, Or.inr (Or.inr rfl), -1, Or.inr (Or.inr (Or.inl rfl)),
            by simp [i]; norm_num⟩
        · exact ⟨0, Or.inr (Or.inl rfl), -2, Or.inr (Or.inr (Or.inr rfl)), by simp [i]⟩
        · exact ⟨0, Or.inr (Or.inl rfl), -1, Or.inr (Or.inr (Or.inl rfl)), by simp [i]⟩
        · exact ⟨2, Or.inl rfl, -2, Or.inr (Or.inr (Or.inr rfl)), by simp [i]⟩
        · exact ⟨0, Or.inr (Or.inl rfl), 1, Or.inr (Or.inl rfl), by simp [i]⟩
        · exact ⟨0, Or.inr (Or.inl rfl), 2, Or.inl rfl, by simp [i]⟩
        · exact ⟨2, Or.inl rfl, 1, Or.inr (Or.inl rfl), by simp [i]; norm_num⟩
        · exact ⟨2, Or.inl rfl, 2, Or.inl rfl, by simp [i]; norm_num⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hpair
      obtain ⟨χ₁, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ (ZMod 4) S₄ a).mp
        ((zmod4_eigenvalues a).mpr ha)
      obtain ⟨χ₂, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ (ZMod 6) S₆ b).mp
        ((zmod6_eigenvalues b).mpr hb)
      exact ⟨prodAddChar χ₁ χ₂, (charSum_cartesianConnectionSet hS₄ χ₁ χ₂).trans hab⟩
  have hrat : ∀ x ∈ cayleyEigenvalues ℚ (ZMod 4 × ZMod 6) S,
      ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x := by
    intro x hx
    rw [heigS, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact ⟨(k : ℚ), rfl⟩
  have hcardS : (cayleyEigenvalues ℚ (ZMod 4 × ZMod 6) S).card = 9 := by
    rw [heigS, Finset.card_image_of_injective _ fun a b h ↦ by
      have h' := (RingHom.injective (algebraMap ℚ (AlgebraicClosure ℚ))) h
      exact Int.cast_injective h']
    decide
  obtain ⟨hne, hdimS, hidem⟩ := spectralAlgebraEquivFinOfEigenvaluesInRat hS hrat hcardS
  refine ⟨hdim4, hdim6, hne, hdimS, ?_, ?_⟩
  · rw [hdimS, hdim4, hdim6]
    norm_num
  · intro instF
    simpa using @hidem instF

end ExampleC4BoxC6

end Papers.arxiv_2609_09222
