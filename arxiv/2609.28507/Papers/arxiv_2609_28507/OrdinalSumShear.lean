module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congyi Luo, "A proof of the
   Athanasiadis-Chapoton ordinal-sum conjecture", arXiv:2609.28507v1,
   https://arxiv.org/abs/2609.28507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2609_28507.MinkowskiGauge

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Piecewise Unimodular Shear from Free Sums to Ordinal Sums

This module formalizes Section 3 (together with Theorem 1.2 and the free-sum and
piecewise-unimodularity definitions from Section 1.2) of Congyi Luo, *A proof of the
Athanasiadis–Chapoton ordinal-sum conjecture* (`arXiv:2609.28507v1`), under standard Lean axioms.

Given finite nonempty preorders $(A, \le)$ and $(B, \le)$, their ordinal sum is represented on the
lexicographic sum `A ⊕ₗ B`. We construct $\Phi(x, y) = (x + \|y_+\|_\infty \mathbf{1}_A, y)$ and
its inverse $\Phi^{-1}(u, v) = (u - \|v_+\|_\infty \mathbf{1}_A, v)$, prove Minkowski-functional
additivity $\gamma_{A \oplus B}(\Phi(x, y)) = \gamma_A(x) + \gamma_B(y)$, show that $\Phi$ and
$\Phi^{-1}$ are positively homogeneous piecewise unimodular homeomorphisms inducing a bijection on
$\mathbb{Z}^{A \oplus B}$, establish $\Phi(m(\mathcal{R}_A^\vee \oplus \mathcal{R}_B^\vee)) =
m \mathcal{R}_{A \oplus B}^\vee$ with lattice-point bijections for all $m \ge 0$, and identify
$\Phi$ with the dual combinatorial mutation $\varphi_{w, F}$.

## Main declarations

- `Papers.arxiv_2609_28507.ordinalPair`, `Papers.arxiv_2609_28507.fstBlock`,
  `Papers.arxiv_2609_28507.sndBlock`: block decomposition on `A ⊕ₗ B`.
- `Papers.arxiv_2609_28507.freeSum`, `Papers.arxiv_2609_28507.IsClosedPolyhedralCone`,
  `Papers.arxiv_2609_28507.IsPiecewiseUnimodular`,
  `Papers.arxiv_2609_28507.existsUnique_intCast_of_isPiecewiseUnimodular_bijective`,
  `Papers.arxiv_2609_28507.intEquivOfPiecewiseUnimodular`: free sums, closed polyhedral cones,
  piecewise unimodular maps, and integer-lattice bijectivity via Cramér inversion over $\mathbb{Z}$.
- `Papers.arxiv_2609_28507.ordinalShear`, `Papers.arxiv_2609_28507.ordinalShearInv`,
  `Papers.arxiv_2609_28507.ordinalShearHomeomorph`,
  `Papers.arxiv_2609_28507.orderReversingMajorant_ordinalShear_inl`,
  `Papers.arxiv_2609_28507.orderReversingMajorant_ordinalShear_inr`,
  `Papers.arxiv_2609_28507.preorderGauge_ordinalShear_ordinalPair`,
  `Papers.arxiv_2609_28507.preorderGauge_ordinalShear`: the shear homeomorphism $\Phi$, majorant
  block formulas, and Minkowski-functional additivity.
- `Papers.arxiv_2609_28507.shearNegCone`, `Papers.arxiv_2609_28507.shearMaxCone`,
  `Papers.arxiv_2609_28507.shearPieceMatrix`,
  `Papers.arxiv_2609_28507.isPiecewiseUnimodular_ordinalShear`,
  `Papers.arxiv_2609_28507.isPiecewiseUnimodular_ordinalShearInv`,
  `Papers.arxiv_2609_28507.ordinalShearIntEquiv`,
  `Papers.arxiv_2609_28507.preorderIntScale_ordinalShearIntEquiv`: explicit polyhedral cone cover,
  determinant-$1$ integer matrices, integer-lattice equivalence, and scale additivity.
- `Papers.arxiv_2609_28507.smul_freeSum_polarPreorderPolytope_eq_sublevel`,
  `Papers.arxiv_2609_28507.image_ordinalShear_smul_freeSum`,
  `Papers.arxiv_2609_28507.image_ordinalShear_freeSum`,
  `Papers.arxiv_2609_28507.ordinalShearLatticeDilationEquiv`,
  `Papers.arxiv_2609_28507.ordinalShear_geometric`: free-sum sublevel identity and geometric
  dilation theorem.
- `Papers.arxiv_2609_28507.IsPrimitiveIntVec`, `Papers.arxiv_2609_28507.dualMutationMap`,
  `Papers.arxiv_2609_28507.mutationWeightVec`, `Papers.arxiv_2609_28507.mutationFactorPolytope`,
  `Papers.arxiv_2609_28507.dualMutationMap_eq_ordinalShear`,
  `Papers.arxiv_2609_28507.convex_image_dualMutationMap_freeSum`: dual combinatorial mutation
  realization of $\Phi$.

## Source correspondence

- `sections/introduction.tex` (`arXiv:2609.28507v1`):
  - Lines 38–47: `Papers.arxiv_2609_28507.ordinalPair`, `Papers.arxiv_2609_28507.ordinalPair_def`,
    `Papers.arxiv_2609_28507.ordinalPair_inlₗ`, `Papers.arxiv_2609_28507.ordinalPair_inrₗ`,
    `Papers.arxiv_2609_28507.ordinalPair_zero`, `Papers.arxiv_2609_28507.ordinalPair_add`,
    `Papers.arxiv_2609_28507.ordinalPair_sub`, `Papers.arxiv_2609_28507.ordinalPair_smul`,
    `Papers.arxiv_2609_28507.intCast_ordinalPair`, `Papers.arxiv_2609_28507.fstBlock`,
    `Papers.arxiv_2609_28507.fstBlock_def`, `Papers.arxiv_2609_28507.sndBlock`,
    `Papers.arxiv_2609_28507.sndBlock_def`, `Papers.arxiv_2609_28507.fstBlock_ordinalPair`,
    `Papers.arxiv_2609_28507.sndBlock_ordinalPair`,
    `Papers.arxiv_2609_28507.ordinalPair_fstBlock_sndBlock`, `Papers.arxiv_2609_28507.freeSum`,
    `Papers.arxiv_2609_28507.freeSum_def`, `Papers.arxiv_2609_28507.inl_mem_freeSum`,
    `Papers.arxiv_2609_28507.inr_mem_freeSum`, `Papers.arxiv_2609_28507.convex_freeSum`,
    `Papers.arxiv_2609_28507.zero_mem_freeSum`, `Papers.arxiv_2609_28507.freeSum_nonempty`,
    `Papers.arxiv_2609_28507.IsClosedPolyhedralCone`,
    `Papers.arxiv_2609_28507.isClosedPolyhedralCone_def`,
    `Papers.arxiv_2609_28507.isClosedPolyhedralCone_iff`,
    `Papers.arxiv_2609_28507.isClosed_of_isClosedPolyhedralCone`,
    `Papers.arxiv_2609_28507.smul_mem_of_isClosedPolyhedralCone`,
    `Papers.arxiv_2609_28507.IsPiecewiseUnimodular`,
    `Papers.arxiv_2609_28507.isPiecewiseUnimodular_def`,
    `Papers.arxiv_2609_28507.isPiecewiseUnimodular_iff`,
    `Papers.arxiv_2609_28507.existsUnique_intCast_of_isPiecewiseUnimodular_bijective`,
    `Papers.arxiv_2609_28507.intEquivOfPiecewiseUnimodular`
  - `\label{geometric}`, `\label{shearmap}`, `\label{dilationmap}`, `\label{introidentity}`:
    `Papers.arxiv_2609_28507.ordinalShear`, `Papers.arxiv_2609_28507.ordinalShear_def`,
    `Papers.arxiv_2609_28507.ordinalShearInv`, `Papers.arxiv_2609_28507.ordinalShearInv_def`,
    `Papers.arxiv_2609_28507.ordinalShearHomeomorph`,
    `Papers.arxiv_2609_28507.image_ordinalShear_smul_freeSum`,
    `Papers.arxiv_2609_28507.image_ordinalShear_freeSum`,
    `Papers.arxiv_2609_28507.ordinalShearLatticeDilationEquiv`,
    `Papers.arxiv_2609_28507.ordinalShear_geometric`
- `sections/shear.tex` (`arXiv:2609.28507v1`):
  - `\label{gadd}`, `\label{addidentity}`:
    `Papers.arxiv_2609_28507.orderReversingMajorant_ordinalShear_inl`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_ordinalShear_inr`,
    `Papers.arxiv_2609_28507.preorderGauge_ordinalShear_ordinalPair`,
    `Papers.arxiv_2609_28507.preorderGauge_ordinalShear`
  - `\label{pl}`: `Papers.arxiv_2609_28507.ordinalShear_ordinalPair`,
    `Papers.arxiv_2609_28507.ordinalShearInv_ordinalPair`,
    `Papers.arxiv_2609_28507.ordinalShearInv_ordinalShear`,
    `Papers.arxiv_2609_28507.ordinalShear_ordinalShearInv`,
    `Papers.arxiv_2609_28507.continuous_ordinalShear`,
    `Papers.arxiv_2609_28507.continuous_ordinalShearInv`,
    `Papers.arxiv_2609_28507.ordinalShearHomeomorph_apply`,
    `Papers.arxiv_2609_28507.ordinalShearHomeomorph_symm_apply`,
    `Papers.arxiv_2609_28507.ordinalShear_smul_of_nonneg`,
    `Papers.arxiv_2609_28507.ordinalShearInv_smul_of_nonneg`,
    `Papers.arxiv_2609_28507.shearNegCone`, `Papers.arxiv_2609_28507.shearMaxCone`,
    `Papers.arxiv_2609_28507.shearPieceMatrix`, `Papers.arxiv_2609_28507.det_shearPieceMatrix`,
    `Papers.arxiv_2609_28507.isPiecewiseUnimodular_ordinalShear`,
    `Papers.arxiv_2609_28507.isPiecewiseUnimodular_ordinalShearInv`,
    `Papers.arxiv_2609_28507.ordinalShearIntEquiv`,
    `Papers.arxiv_2609_28507.intCast_ordinalShearIntEquiv`,
    `Papers.arxiv_2609_28507.intCast_ordinalShearIntEquiv_symm`,
    `Papers.arxiv_2609_28507.preorderIntScale_ordinalShearIntEquiv`
  - `\label{freesum}`: `Papers.arxiv_2609_28507.smul_freeSum_polarPreorderPolytope_eq_sublevel`
  - `\label{subsec:mutation}`, `\label{mutationmap}`: `Papers.arxiv_2609_28507.IsPrimitiveIntVec`,
    `Papers.arxiv_2609_28507.isPrimitiveIntVec_def`,
    `Papers.arxiv_2609_28507.isPrimitiveIntVec_iff`, `Papers.arxiv_2609_28507.dualMutationMap`,
    `Papers.arxiv_2609_28507.dualMutationMap_def`, `Papers.arxiv_2609_28507.mutationWeightVec`,
    `Papers.arxiv_2609_28507.mutationWeightVec_def`,
    `Papers.arxiv_2609_28507.mutationFactorPolytope`,
    `Papers.arxiv_2609_28507.mutationFactorPolytope_def`,
    `Papers.arxiv_2609_28507.isPrimitiveIntVec_mutationWeightVec`,
    `Papers.arxiv_2609_28507.mutationFactorPolytope_orthogonal`,
    `Papers.arxiv_2609_28507.exists_finset_mutationFactorPolytope`,
    `Papers.arxiv_2609_28507.csInf_inner_mutationFactorPolytope`,
    `Papers.arxiv_2609_28507.dualMutationMap_eq_ordinalShear`,
    `Papers.arxiv_2609_28507.convex_image_dualMutationMap_freeSum`
-/

@[expose] public section
open scoped Pointwise

namespace Papers.arxiv_2609_28507

open Order LatticePolytope

/-! ### Coordinate block helpers on `A ⊕ₗ B` -/
section Blocks

/-- Combine $x : A \to R$ and $y : B \to R$ into a single function on `A ⊕ₗ B`. -/
def ordinalPair {A B R : Type*} (x : A → R) (y : B → R) : (A ⊕ₗ B) → R :=
  fun s ↦ Sum.elim x y (ofLex s)
/-- Definitional characterization of `Order.ordinalPair`. -/
theorem ordinalPair_def {A B R : Type*} (x : A → R) (y : B → R) :
    ordinalPair x y = fun s ↦ Sum.elim x y (ofLex s) := rfl
@[simp, grind =] lemma ordinalPair_inlₗ {A B R : Type*} (x : A → R) (y : B → R) (a : A) :
    ordinalPair x y (Sum.inlₗ a) = x a := rfl
@[simp, grind =] lemma ordinalPair_inrₗ {A B R : Type*} (x : A → R) (y : B → R) (b : B) :
    ordinalPair x y (Sum.inrₗ b) = y b := rfl
/-- Pairing the two zero vectors yields $0$ on `A ⊕ₗ B`. -/
@[simp] theorem ordinalPair_zero {A B R : Type*} [Zero R] :
    ordinalPair (0 : A → R) (0 : B → R) = 0 := by
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> rfl
/-- Coordinatewise addition distributes over `Order.ordinalPair`. -/
theorem ordinalPair_add {A B R : Type*} [Add R] (x₁ x₂ : A → R) (y₁ y₂ : B → R) :
    ordinalPair (x₁ + x₂) (y₁ + y₂) = ordinalPair x₁ y₁ + ordinalPair x₂ y₂ := by
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> rfl
/-- Coordinatewise subtraction distributes over `Order.ordinalPair`. -/
theorem ordinalPair_sub {A B R : Type*} [Sub R] (x₁ x₂ : A → R) (y₁ y₂ : B → R) :
    ordinalPair (x₁ - x₂) (y₁ - y₂) = ordinalPair x₁ y₁ - ordinalPair x₂ y₂ := by
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> rfl
/-- Scalar multiplication distributes over `Order.ordinalPair`. -/
theorem ordinalPair_smul {A B S R : Type*} [SMul S R] (c : S) (x : A → R) (y : B → R) :
    ordinalPair (c • x) (c • y) = c • ordinalPair x y := by
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> rfl
/-- `LatticePolytope.intCast` commutes with `Order.ordinalPair`. -/
theorem intCast_ordinalPair {A B : Type*} (x : A → ℤ) (y : B → ℤ) :
    LatticePolytope.intCast (ordinalPair x y) =
      ordinalPair (LatticePolytope.intCast x) (LatticePolytope.intCast y) := by
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> rfl
/-- First coordinate block $z|_A : A \to R$ of a function $z$ on `A ⊕ₗ B`. -/
def fstBlock {A B R : Type*} (z : (A ⊕ₗ B) → R) : A → R := fun a ↦ z (Sum.inlₗ a)
/-- Definitional characterization of `Order.fstBlock`. -/
theorem fstBlock_def {A B R : Type*} (z : (A ⊕ₗ B) → R) :
    fstBlock z = fun a ↦ z (Sum.inlₗ a) := rfl
/-- Second coordinate block $z|_B : B \to R$ of a function $z$ on `A ⊕ₗ B`. -/
def sndBlock {A B R : Type*} (z : (A ⊕ₗ B) → R) : B → R := fun b ↦ z (Sum.inrₗ b)
/-- Definitional characterization of `Order.sndBlock`. -/
theorem sndBlock_def {A B R : Type*} (z : (A ⊕ₗ B) → R) :
    sndBlock z = fun b ↦ z (Sum.inrₗ b) := rfl
@[simp] lemma fstBlock_ordinalPair {A B R : Type*} (x : A → R) (y : B → R) :
    fstBlock (ordinalPair x y) = x := rfl
@[simp] lemma sndBlock_ordinalPair {A B R : Type*} (x : A → R) (y : B → R) :
    sndBlock (ordinalPair x y) = y := rfl
@[simp] lemma ordinalPair_fstBlock_sndBlock {A B R : Type*} (z : (A ⊕ₗ B) → R) :
    ordinalPair (fstBlock z) (sndBlock z) = z := by
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> rfl
private lemma sum_ordinalSum {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]
    (f : (A ⊕ₗ B) → M) :
    (∑ s : A ⊕ₗ B, f s) = (∑ a : A, f (Sum.inlₗ a)) + (∑ b : B, f (Sum.inrₗ b)) :=
  (toLex.sum_comp f).symm.trans (Fintype.sum_sum_type fun t ↦ f (toLex t))
end Blocks

/-! ### Free sums, closed polyhedral cones, and piecewise unimodular maps -/

section FreeSumAndPiecewiseUnimodular

/-- The free sum $P \oplus Q = \mathrm{conv}((P \times \{0\}) \cup (\{0\} \times Q))$ in
$\mathbb{R}^{A \oplus B}$. -/
noncomputable def freeSum {A B : Type*} (P : Set (A → ℝ)) (Q : Set (B → ℝ)) :
    Set ((A ⊕ₗ B) → ℝ) :=
  convexHull ℝ ({ordinalPair x 0 | x ∈ P} ∪ {ordinalPair 0 y | y ∈ Q})
/-- Definitional characterization of `Papers.arxiv_2609_28507.freeSum`. -/
theorem freeSum_def {A B : Type*} (P : Set (A → ℝ)) (Q : Set (B → ℝ)) :
    freeSum P Q =
      convexHull ℝ ({ordinalPair x 0 | x ∈ P} ∪ {ordinalPair 0 y | y ∈ Q}) := rfl
/-- Embedding the first factor $x \mapsto (x, 0)$ maps $P$ into `freeSum P Q`. -/
theorem inl_mem_freeSum {A B : Type*} {P : Set (A → ℝ)} {Q : Set (B → ℝ)} {x : A → ℝ}
    (hx : x ∈ P) : ordinalPair x 0 ∈ freeSum P Q :=
  subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩)
/-- Embedding the second factor $y \mapsto (0, y)$ maps $Q$ into `freeSum P Q`. -/
theorem inr_mem_freeSum {A B : Type*} {P : Set (A → ℝ)} {Q : Set (B → ℝ)} {y : B → ℝ}
    (hy : y ∈ Q) : ordinalPair 0 y ∈ freeSum P Q :=
  subset_convexHull ℝ _ (Or.inr ⟨y, hy, rfl⟩)
/-- Every free sum `Papers.arxiv_2609_28507.freeSum P Q` is convex over $\mathbb{R}$. -/
theorem convex_freeSum {A B : Type*} (P : Set (A → ℝ)) (Q : Set (B → ℝ)) :
    Convex ℝ (freeSum P Q) := convex_convexHull ℝ _
/-- If either factor contains the origin, then $0$ belongs to `freeSum P Q`. -/
theorem zero_mem_freeSum {A B : Type*} {P : Set (A → ℝ)} {Q : Set (B → ℝ)}
    (h : (0 : A → ℝ) ∈ P ∨ (0 : B → ℝ) ∈ Q) : (0 : (A ⊕ₗ B) → ℝ) ∈ freeSum P Q := by
  rcases h with hP | hQ
  · simpa only [ordinalPair_zero] using inl_mem_freeSum (Q := Q) hP
  · simpa only [ordinalPair_zero] using inr_mem_freeSum (P := P) hQ
/-- If either factor is nonempty, then `Papers.arxiv_2609_28507.freeSum P Q` is nonempty. -/
theorem freeSum_nonempty {A B : Type*} {P : Set (A → ℝ)} {Q : Set (B → ℝ)}
    (h : P.Nonempty ∨ Q.Nonempty) : (freeSum P Q).Nonempty := by
  rcases h with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact ⟨ordinalPair x 0, inl_mem_freeSum hx⟩
  · exact ⟨ordinalPair 0 y, inr_mem_freeSum hy⟩
/-- A subset $C \subseteq \mathbb{R}^I$ is a closed polyhedral cone if it is cut out by finitely
many homogeneous linear inequalities $\sum_{i \in I} a_{r, i} z_i \le 0$. -/
def IsClosedPolyhedralCone {I : Type*} [Fintype I] (C : Set (I → ℝ)) : Prop :=
  ∃ (m : ℕ) (a : Fin m → I → ℝ), C = {z | ∀ r, ∑ i : I, a r i * z i ≤ 0}
/-- Definitional characterization of `Papers.arxiv_2609_28507.IsClosedPolyhedralCone`. -/
theorem isClosedPolyhedralCone_def {I : Type*} [Fintype I] (C : Set (I → ℝ)) :
    IsClosedPolyhedralCone C =
      ∃ (m : ℕ) (a : Fin m → I → ℝ), C = {z | ∀ r, ∑ i : I, a r i * z i ≤ 0} := rfl
@[simp, grind =] lemma isClosedPolyhedralCone_iff {I : Type*} [Fintype I] {C : Set (I → ℝ)} :
    IsClosedPolyhedralCone C ↔
      ∃ (m : ℕ) (a : Fin m → I → ℝ), C = {z | ∀ r, ∑ i : I, a r i * z i ≤ 0} := Iff.rfl
/-- Every `IsClosedPolyhedralCone` is topologically closed in $\mathbb{R}^I$. -/
theorem isClosed_of_isClosedPolyhedralCone {I : Type*} [Fintype I] {C : Set (I → ℝ)}
    (hC : IsClosedPolyhedralCone C) : IsClosed C := by
  rcases hC with ⟨m, a, rfl⟩
  have hEq : {z : I → ℝ | ∀ r : Fin m, ∑ i : I, a r i * z i ≤ 0} =
      ⋂ r : Fin m, {z : I → ℝ | ∑ i : I, a r i * z i ≤ 0} := by ext z; simp
  rw [hEq]; exact isClosed_iInter fun r ↦ isClosed_le (by fun_prop) continuous_const
/-- Every `Papers.arxiv_2609_28507.IsClosedPolyhedralCone` is closed under nonnegative scaling. -/
theorem smul_mem_of_isClosedPolyhedralCone {I : Type*} [Fintype I] {C : Set (I → ℝ)}
    (hC : IsClosedPolyhedralCone C) {c : ℝ} (hc : 0 ≤ c) {z : I → ℝ} (hz : z ∈ C) :
    c • z ∈ C := by
  rcases hC with ⟨m, a, rfl⟩; intro r
  have hmul : ∑ i : I, a r i * (c • z) i = c * ∑ i : I, a r i * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply]; ring
  rw [hmul]; exact mul_nonpos_of_nonneg_of_nonpos hc (hz r)
/-- A map $T : \mathbb{R}^I \to \mathbb{R}^I$ is piecewise unimodular if $\mathbb{R}^I$ is covered
by finitely many closed polyhedral cones on each of which $T$ is given by an integer matrix of
determinant $\pm 1$. -/
def IsPiecewiseUnimodular {I : Type*} [Fintype I] (T : (I → ℝ) → (I → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (C : κ → Set (I → ℝ)) (M : κ → Matrix I I ℤ),
    (∀ k, IsClosedPolyhedralCone (C k)) ∧ (⋃ k, C k) = Set.univ ∧
      (∀ k, let _ := Classical.decEq I; IsUnit (M k).det) ∧
      ∀ k, ∀ z ∈ C k, T z = fun i ↦ ∑ j : I, (M k i j : ℝ) * z j
/-- Definitional characterization of `Papers.arxiv_2609_28507.IsPiecewiseUnimodular`. -/
theorem isPiecewiseUnimodular_def {I : Type*} [Fintype I] (T : (I → ℝ) → (I → ℝ)) :
    IsPiecewiseUnimodular T =
      ∃ (κ : Type) (_ : Fintype κ) (C : κ → Set (I → ℝ)) (M : κ → Matrix I I ℤ),
        (∀ k, IsClosedPolyhedralCone (C k)) ∧ (⋃ k, C k) = Set.univ ∧
          (∀ k, let _ := Classical.decEq I; IsUnit (M k).det) ∧
          ∀ k, ∀ z ∈ C k, T z = fun i ↦ ∑ j : I, (M k i j : ℝ) * z j := rfl
@[simp, grind =] lemma isPiecewiseUnimodular_iff {I : Type*} [Fintype I]
    {T : (I → ℝ) → (I → ℝ)} :
    IsPiecewiseUnimodular T ↔
      ∃ (κ : Type) (_ : Fintype κ) (C : κ → Set (I → ℝ)) (M : κ → Matrix I I ℤ),
        (∀ k, IsClosedPolyhedralCone (C k)) ∧ (⋃ k, C k) = Set.univ ∧
          (∀ k, let _ := Classical.decEq I; IsUnit (M k).det) ∧
          ∀ k, ∀ z ∈ C k, T z = fun i ↦ ∑ j : I, (M k i j : ℝ) * z j := Iff.rfl
/-- Every bijective piecewise unimodular map maps $\mathbb{Z}^I$ bijectively onto itself. -/
theorem existsUnique_intCast_of_isPiecewiseUnimodular_bijective {I : Type*} [Fintype I]
    {T : (I → ℝ) → (I → ℝ)} (hT : IsPiecewiseUnimodular T) (hbij : Function.Bijective T) :
    (∀ z : I → ℤ, ∃! w : I → ℤ, T (intCast z) = intCast w) ∧
      (∀ w : I → ℤ, ∃! z : I → ℤ, T (intCast z) = intCast w) := by
  rcases hT with ⟨κ, _, C, M, _, hcov, hdet, hpiece⟩; refine ⟨fun z ↦ ?_, fun w ↦ ?_⟩
  · rcases Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (intCast z)) with ⟨k, hzk⟩
    refine ⟨fun i ↦ ∑ j : I, M k i j * z j, ?_, fun w' hw' ↦ ?_⟩
    · rw [hpiece k (intCast z) hzk]; funext i; simp [intCast_apply]
    · apply intCast_injective; rw [← hw', hpiece k (intCast z) hzk]; funext i; simp [intCast_apply]
  · obtain ⟨x, hx⟩ := hbij.2 (intCast w)
    rcases Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x) with ⟨k, hxk⟩
    let _ : DecidableEq I := Classical.decEq I; let N : Matrix I I ℤ := (M k)⁻¹
    have hNM : N * M k = 1 := Matrix.nonsing_inv_mul (M k) (hdet k)
    let z : I → ℤ := fun p ↦ ∑ i : I, N p i * w i
    have hzx : intCast z = x := funext fun p ↦ by
      have hxp : ∀ i : I, (w i : ℝ) = ∑ j : I, (M k i j : ℝ) * x j := fun i ↦ by
        simpa only [intCast_apply] using congrFun (hx.symm.trans (hpiece k x hxk)) i
      have hdist : ∀ i : I, (N p i : ℝ) * ∑ j : I, (M k i j : ℝ) * x j =
          ∑ j : I, ((N p i : ℝ) * (M k i j : ℝ)) * x j := fun i ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      calc
        intCast z p = ∑ i : I, (N p i : ℝ) * (w i : ℝ) := by
          dsimp only [z]; rw [intCast_apply, Int.cast_sum]; simp only [Int.cast_mul]
        _ = ∑ i : I, (N p i : ℝ) * ∑ j : I, (M k i j : ℝ) * x j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hxp i]
        _ = ∑ j : I, (∑ i : I, (N p i : ℝ) * (M k i j : ℝ)) * x j := by
          rw [Finset.sum_congr rfl fun i _ ↦ hdist i, Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ (x j)).symm
        _ = ∑ j : I, (((N * M k) p j : ℤ) : ℝ) * x j := Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mul_apply, Int.cast_sum]
          exact congrArg (· * x j) (Finset.sum_congr rfl fun i _ ↦ (Int.cast_mul _ _).symm)
        _ = x p := by
          rw [hNM, Finset.sum_eq_single p]; · simp
          · intro j _ hjp; simp [Matrix.one_apply_ne hjp.symm]
          · intro hp; exact absurd (Finset.mem_univ p) hp
    refine ⟨z, ?_, fun z' hz' ↦ intCast_injective (hbij.1 (hz'.trans (hzx.symm ▸ hx.symm)))⟩
    dsimp only; rw [hzx, hx]
/-- Canonical integer-lattice bijection $\mathbb{Z}^I \simeq \mathbb{Z}^I$ induced by any bijective
piecewise unimodular map $T : \mathbb{R}^I \to \mathbb{R}^I$. -/
noncomputable def intEquivOfPiecewiseUnimodular {I : Type*} [Fintype I]
    {T : (I → ℝ) → (I → ℝ)} (hT : IsPiecewiseUnimodular T) (hbij : Function.Bijective T) :
    (I → ℤ) ≃ (I → ℤ) :=
  let hex := existsUnique_intCast_of_isPiecewiseUnimodular_bijective hT hbij
  { toFun := fun z ↦ (hex.1 z).exists.choose
    invFun := fun w ↦ (hex.2 w).exists.choose
    left_inv := fun z ↦ intCast_injective <| hbij.1 <|
      ((hex.2 ((hex.1 z).exists.choose)).exists.choose_spec).trans (hex.1 z).exists.choose_spec.symm
    right_inv := fun w ↦ intCast_injective <|
      ((hex.1 ((hex.2 w).exists.choose)).exists.choose_spec).symm.trans
        (hex.2 w).exists.choose_spec }
end FreeSumAndPiecewiseUnimodular

/-! ### Shear homeomorphism and Minkowski-functional additivity -/
section ShearAndAdditivity

/-- The ordinal-sum shear $\Phi(x, y) = (x + \|y_+\|_\infty \mathbf{1}_A, y)$. -/
noncomputable def ordinalShear (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) : (A ⊕ₗ B) → ℝ :=
  ordinalPair (fstBlock z + fun _ ↦ ‖posPart (sndBlock z)‖) (sndBlock z)
/-- Definitional characterization of `Order.ordinalShear`. -/
theorem ordinalShear_def (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    ordinalShear A B z =
      ordinalPair (fstBlock z + fun _ ↦ ‖posPart (sndBlock z)‖) (sndBlock z) := rfl
/-- The inverse shear $\Phi^{-1}(u, v) = (u - \|v_+\|_\infty \mathbf{1}_A, v)$. -/
noncomputable def ordinalShearInv (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) : (A ⊕ₗ B) → ℝ :=
  ordinalPair (fstBlock z - fun _ ↦ ‖posPart (sndBlock z)‖) (sndBlock z)
/-- Definitional characterization of `Order.ordinalShearInv`. -/
theorem ordinalShearInv_def (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    ordinalShearInv A B z =
      ordinalPair (fstBlock z - fun _ ↦ ‖posPart (sndBlock z)‖) (sndBlock z) := rfl
@[simp] theorem ordinalShear_ordinalPair (A B : Type*) [Fintype B] (x : A → ℝ) (y : B → ℝ) :
    ordinalShear A B (ordinalPair x y) = ordinalPair (x + fun _ ↦ ‖posPart y‖) y := rfl
@[simp] theorem ordinalShearInv_ordinalPair (A B : Type*) [Fintype B] (u : A → ℝ) (v : B → ℝ) :
    ordinalShearInv A B (ordinalPair u v) = ordinalPair (u - fun _ ↦ ‖posPart v‖) v := rfl
@[simp] theorem ordinalShearInv_ordinalShear (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    ordinalShearInv A B (ordinalShear A B z) = z := by simp [ordinalShear_def, ordinalShearInv_def]
@[simp] theorem ordinalShear_ordinalShearInv (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    ordinalShear A B (ordinalShearInv A B z) = z := by simp [ordinalShear_def, ordinalShearInv_def]
private lemma continuous_norm_posPart_sndBlock (A B : Type*) [Fintype B] :
    Continuous (fun z : (A ⊕ₗ B) → ℝ ↦ ‖posPart (sndBlock z)‖) :=
  continuous_norm.comp (continuous_pi fun b ↦ (continuous_apply (Sum.inrₗ b)).max continuous_const)
/-- Continuity of `Order.ordinalShear A B`. -/
theorem continuous_ordinalShear (A B : Type*) [Fintype B] : Continuous (ordinalShear A B) := by
  rw [continuous_pi_iff]; intro s; rcases toLex.surjective s with ⟨a | b, rfl⟩
  · exact (continuous_apply (Sum.inlₗ a)).add (continuous_norm_posPart_sndBlock A B)
  · exact continuous_apply (Sum.inrₗ b)
/-- Continuity of `Order.ordinalShearInv A B`. -/
theorem continuous_ordinalShearInv (A B : Type*) [Fintype B] :
    Continuous (ordinalShearInv A B) := by
  rw [continuous_pi_iff]; intro s; rcases toLex.surjective s with ⟨a | b, rfl⟩
  · exact (continuous_apply (Sum.inlₗ a)).sub (continuous_norm_posPart_sndBlock A B)
  · exact continuous_apply (Sum.inrₗ b)
/-- Bundled homeomorphism $\Phi : \mathbb{R}^{A \oplus B} \simeq_t \mathbb{R}^{A \oplus B}$. -/
noncomputable def ordinalShearHomeomorph (A B : Type*) [Fintype B] :
    ((A ⊕ₗ B) → ℝ) ≃ₜ ((A ⊕ₗ B) → ℝ) where
  toFun := ordinalShear A B
  invFun := ordinalShearInv A B
  left_inv := ordinalShearInv_ordinalShear A B
  right_inv := ordinalShear_ordinalShearInv A B
  continuous_toFun := continuous_ordinalShear A B
  continuous_invFun := continuous_ordinalShearInv A B
@[simp] lemma ordinalShearHomeomorph_apply (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    ordinalShearHomeomorph A B z = ordinalShear A B z := rfl
@[simp] lemma ordinalShearHomeomorph_symm_apply (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    (ordinalShearHomeomorph A B).symm z = ordinalShearInv A B z := rfl
private lemma orderReversingMajorant_ordinalShear_le {A B : Type*} [Preorder A] [Preorder B]
    [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) :
    orderReversingMajorant (ordinalShear A B (ordinalPair x y)) ≤
      ordinalPair (orderReversingMajorant x + fun _ ↦ ‖posPart y‖) (orderReversingMajorant y) := by
  refine orderReversingMajorant_le_of_antitone ?_ ?_ ?_
  · intro s; rcases toLex.surjective s with ⟨a | b, rfl⟩
    · exact add_nonneg (orderReversingMajorant_nonneg x a) (norm_nonneg _)
    · exact orderReversingMajorant_nonneg y b
  · intro s₁ s₂ hs
    rcases toLex.surjective s₁ with ⟨a₁ | b₁, rfl⟩ <;>
      rcases toLex.surjective s₂ with ⟨a₂ | b₂, rfl⟩
    · exact add_le_add_left (antitone_orderReversingMajorant x (Sum.Lex.inl_le_inl_iff.mp hs)) _
    · have hyb : orderReversingMajorant y b₂ ≤ ‖posPart y‖ := by
        rw [← norm_orderReversingMajorant y]
        simpa only [Real.norm_of_nonneg (orderReversingMajorant_nonneg y b₂)] using
          norm_le_pi_norm (orderReversingMajorant y) b₂
      exact hyb.trans (le_add_of_nonneg_left (orderReversingMajorant_nonneg x a₁))
    · exact absurd hs Sum.Lex.not_inr_le_inl
    · exact antitone_orderReversingMajorant y (Sum.Lex.inr_le_inr_iff.mp hs)
  · intro s; rcases toLex.surjective s with ⟨a | b, rfl⟩
    · exact add_le_add_left (le_orderReversingMajorant x a) _
    · exact le_orderReversingMajorant y b
/-- On block $B$, the order-reversing majorant of $\Phi(x, y)$ coincides with that of $y$. -/
theorem orderReversingMajorant_ordinalShear_inr {A B : Type*} [Preorder A] [Preorder B]
    [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) (j : B) :
    orderReversingMajorant (ordinalShear A B (ordinalPair x y)) (Sum.inrₗ j) =
      orderReversingMajorant y j :=
  le_antisymm (orderReversingMajorant_ordinalShear_le x y (Sum.inrₗ j)) <|
    orderReversingMajorant_le_of_antitone
      (fun k ↦ orderReversingMajorant_nonneg _ (Sum.inrₗ k))
      (fun _ _ h ↦ antitone_orderReversingMajorant (ordinalShear A B (ordinalPair x y))
        (Sum.Lex.inr_le_inr_iff.mpr h))
      (fun k ↦ le_orderReversingMajorant _ (Sum.inrₗ k)) j
/-- On block $A$, the majorant of $\Phi(x, y)$ equals $\widehat{x}_i + \|y_+\|_\infty$. -/
theorem orderReversingMajorant_ordinalShear_inl {A B : Type*} [Preorder A] [Preorder B]
    [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) (i : A) :
    orderReversingMajorant (ordinalShear A B (ordinalPair x y)) (Sum.inlₗ i) =
      orderReversingMajorant x i + ‖posPart y‖ := by
  refine le_antisymm (orderReversingMajorant_ordinalShear_le x y (Sum.inlₗ i)) ?_
  set z := ordinalShear A B (ordinalPair x y)
  have hb_le : ∀ a : A, ‖posPart y‖ ≤ orderReversingMajorant z (Sum.inlₗ a) := fun a ↦ by
    by_cases hB : Nonempty B
    · rw [← norm_orderReversingMajorant y, pi_norm_le_iff_of_nonempty]; intro k
      rw [Real.norm_of_nonneg (orderReversingMajorant_nonneg y k),
        ← orderReversingMajorant_ordinalShear_inr x y k]
      exact antitone_orderReversingMajorant z (Sum.Lex.inl_le_inr a k)
    · have : IsEmpty B := not_nonempty_iff.mp hB
      rw [norm_posPart_of_isEmpty]; exact orderReversingMajorant_nonneg z (Sum.inlₗ a)
  exact le_sub_iff_add_le.mp <| orderReversingMajorant_le_of_antitone
    (v := fun a ↦ orderReversingMajorant z (Sum.inlₗ a) - ‖posPart y‖)
    (fun a ↦ sub_nonneg.mpr (hb_le a))
    (fun _ _ h ↦ sub_le_sub_right (antitone_orderReversingMajorant z (Sum.Lex.inl_le_inl_iff.mpr h))
      _) (fun a ↦ le_sub_iff_add_le.mpr (le_orderReversingMajorant z (Sum.inlₗ a))) i
/-- Additivity of the Minkowski functional under $\Phi$:
$\gamma_{A \oplus B}(\Phi(x, y)) = \gamma_A(x) + \gamma_B(y)$. -/
theorem preorderGauge_ordinalShear_ordinalPair {A B : Type*} [Preorder A] [Preorder B]
    [Finite A] [Fintype B] [Nonempty A] [Nonempty B] (x : A → ℝ) (y : B → ℝ) :
    preorderGauge (A ⊕ₗ B) (ordinalShear A B (ordinalPair x y)) =
      preorderGauge A x + preorderGauge B y := by
  have := Fintype.ofFinite A; set z := ordinalShear A B (ordinalPair x y)
  have hmaj : orderReversingMajorant z =
      ordinalPair (orderReversingMajorant x + fun _ ↦ ‖posPart y‖) (orderReversingMajorant y) := by
    funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩
    · exact orderReversingMajorant_ordinalShear_inl x y a
    · exact orderReversingMajorant_ordinalShear_inr x y b
  have hnorm : ‖posPart z‖ = ‖posPart x‖ + ‖posPart y‖ := by
    rw [← norm_orderReversingMajorant z, hmaj]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_) ?_
    · rcases toLex.surjective s with ⟨a | b, rfl⟩
      · rw [ordinalPair_inlₗ, Pi.add_apply,
          Real.norm_of_nonneg (add_nonneg (orderReversingMajorant_nonneg x a) (norm_nonneg _)),
          ← norm_orderReversingMajorant x]
        have hxa := norm_le_pi_norm (orderReversingMajorant x) a
        rw [Real.norm_of_nonneg (orderReversingMajorant_nonneg x a)] at hxa; linarith
      · rw [ordinalPair_inrₗ, Real.norm_of_nonneg (orderReversingMajorant_nonneg y b),
          ← norm_orderReversingMajorant y]
        have hyb := norm_le_pi_norm (orderReversingMajorant y) b
        rw [Real.norm_of_nonneg (orderReversingMajorant_nonneg y b)] at hyb
        linarith [norm_nonneg (posPart x)]
    · rw [← norm_orderReversingMajorant x]
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
        (fun a ↦ orderReversingMajorant x a)
      have hsup : ‖orderReversingMajorant x‖ = orderReversingMajorant x a₀ :=
        le_antisymm ((pi_norm_le_iff_of_nonempty (f := orderReversingMajorant x)).mpr fun a ↦ by
          rw [Real.norm_of_nonneg (orderReversingMajorant_nonneg x a), ha₀.symm]
          exact Finset.le_sup' (fun a' ↦ orderReversingMajorant x a') (Finset.mem_univ a))
          (by simpa only [Real.norm_of_nonneg (orderReversingMajorant_nonneg x a₀)] using
            norm_le_pi_norm (orderReversingMajorant x) a₀)
      have hle := norm_le_pi_norm
        (ordinalPair (orderReversingMajorant x + fun _ ↦ ‖posPart y‖) (orderReversingMajorant y))
        (Sum.inlₗ a₀)
      rwa [ordinalPair_inlₗ, Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (orderReversingMajorant_nonneg x a₀) (norm_nonneg _)),
        ← hsup] at hle
  have hl1 : l1Norm (orderReversingMajorant z - z) =
      l1Norm (orderReversingMajorant x - x) + l1Norm (orderReversingMajorant y - y) := by
    have hdiff : orderReversingMajorant z - z =
        ordinalPair (orderReversingMajorant x - x) (orderReversingMajorant y - y) := by
      rw [hmaj]; funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;> simp [z]
    rw [hdiff, l1Norm_def, l1Norm_def, l1Norm_def, sum_ordinalSum]; rfl
  rw [preorderGauge_eq_norm_posPart_add_l1Norm, preorderGauge_eq_norm_posPart_add_l1Norm,
    preorderGauge_eq_norm_posPart_add_l1Norm, hnorm, hl1]; ring
/-- Additivity of the Minkowski functional under `Order.ordinalShear`. -/
theorem preorderGauge_ordinalShear {A B : Type*} [Preorder A] [Preorder B]
    [Finite A] [Fintype B] [Nonempty A] [Nonempty B] (z : (A ⊕ₗ B) → ℝ) :
    preorderGauge (A ⊕ₗ B) (ordinalShear A B z) =
      preorderGauge A (fstBlock z) + preorderGauge B (sndBlock z) := by
  simpa only [ordinalPair_fstBlock_sndBlock] using
    preorderGauge_ordinalShear_ordinalPair (fstBlock z) (sndBlock z)
end ShearAndAdditivity

/-! ### Unimodular linear pieces and integer-lattice bijection -/

section PiecewiseUnimodular
/-- Positive homogeneity of `Order.ordinalShear A B` for $c \ge 0$. -/
theorem ordinalShear_smul_of_nonneg (A B : Type*) [Fintype B] {c : ℝ} (hc : 0 ≤ c)
    (z : (A ⊕ₗ B) → ℝ) : ordinalShear A B (c • z) = c • ordinalShear A B z := by
  have hsnd : sndBlock (c • z) = c • sndBlock z := rfl
  have hfst : fstBlock (c • z) = c • fstBlock z := rfl
  rw [ordinalShear_def, ordinalShear_def, hsnd, hfst, posPart_smul_of_nonneg hc, norm_smul,
    Real.norm_of_nonneg hc, ← ordinalPair_smul]; congr 1; funext a; simp [Pi.smul_apply, mul_add]
/-- Positive homogeneity of `Order.ordinalShearInv A B` for $c \ge 0$. -/
theorem ordinalShearInv_smul_of_nonneg (A B : Type*) [Fintype B] {c : ℝ} (hc : 0 ≤ c)
    (z : (A ⊕ₗ B) → ℝ) : ordinalShearInv A B (c • z) = c • ordinalShearInv A B z := by
  have hsnd : sndBlock (c • z) = c • sndBlock z := rfl
  have hfst : fstBlock (c • z) = c • fstBlock z := rfl
  rw [ordinalShearInv_def, ordinalShearInv_def, hsnd, hfst, posPart_smul_of_nonneg hc, norm_smul,
    Real.norm_of_nonneg hc, ← ordinalPair_smul]; congr 1; funext a; simp [Pi.smul_apply, mul_sub]

/-- Nonpositive cone $C_- = \{(x, y) : \forall j \in B,\, y_j \le 0\}$. -/
def shearNegCone (A B : Type*) : Set ((A ⊕ₗ B) → ℝ) := {z | ∀ j : B, sndBlock z j ≤ 0}
/-- Maximal-coordinate cone $C_j = \{(x, y) : 0 \le y_j \land \forall k \in B,\, y_k \le y_j\}$. -/
def shearMaxCone (A B : Type*) (j : B) : Set ((A ⊕ₗ B) → ℝ) :=
  {z | 0 ≤ sndBlock z j ∧ ∀ k : B, sndBlock z k ≤ sndBlock z j}
private lemma isClosedPolyhedralCone_of_fintype {I ρ : Type*} [Fintype I] [Finite ρ]
    (a : ρ → I → ℝ) :
    IsClosedPolyhedralCone {z : I → ℝ | ∀ r : ρ, ∑ i : I, a r i * z i ≤ 0} := by
  have := Fintype.ofFinite ρ
  let e : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  exact ⟨Fintype.card ρ, fun r ↦ a (e.symm r), by
    ext z; exact ⟨fun h r ↦ h (e.symm r), fun h r ↦ by simpa using h (e r)⟩⟩
private lemma isClosedPolyhedralCone_shearNegCone (A B : Type*) [Fintype A] [Fintype B] :
    IsClosedPolyhedralCone (shearNegCone A B) := by
  classical
  have hEq : shearNegCone A B = {z : (A ⊕ₗ B) → ℝ | ∀ j : B,
      ∑ s : A ⊕ₗ B, (if s = Sum.inrₗ j then (1 : ℝ) else 0) * z s ≤ 0} := by
    ext z; simp [shearNegCone, sndBlock_def]
  rw [hEq]; exact isClosedPolyhedralCone_of_fintype _
private lemma isClosedPolyhedralCone_shearMaxCone (A B : Type*) [Fintype A] [Fintype B] (j : B) :
    IsClosedPolyhedralCone (shearMaxCone A B j) := by
  classical
  let coeff : Option B → (A ⊕ₗ B) → ℝ := Option.elim'
    (fun s ↦ if s = Sum.inrₗ j then -1 else 0)
    (fun k s ↦ (if s = Sum.inrₗ k then 1 else 0) - (if s = Sum.inrₗ j then 1 else 0))
  have hEq : shearMaxCone A B j =
      {z : (A ⊕ₗ B) → ℝ | ∀ o : Option B, ∑ s : A ⊕ₗ B, coeff o s * z s ≤ 0} := by
    ext z; simp only [shearMaxCone, Set.mem_ofPred_eq, Option.forall]
    refine ⟨fun ⟨hj0, hjk⟩ ↦ ⟨?_, fun k ↦ ?_⟩, fun ⟨hnone, hsome⟩ ↦ ⟨?_, fun k ↦ ?_⟩⟩
    · simp [coeff, sndBlock_def] at hj0 ⊢; linarith
    · have h : z (Sum.inrₗ k) ≤ z (Sum.inrₗ j) := hjk k; simp [coeff, sub_mul]; linarith
    · simp [coeff, sndBlock_def] at hnone ⊢; linarith
    · simpa [coeff, sub_mul, sndBlock_def] using hsome k
  rw [hEq]; exact isClosedPolyhedralCone_of_fintype coeff
private lemma iUnion_shearCones_eq_univ (A B : Type*) [Finite B] :
    (⋃ o : Option B, Option.elim' (shearNegCone A B) (shearMaxCone A B) o) = Set.univ := by
  have := Fintype.ofFinite B
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Option.exists]
  by_cases hneg : ∀ j : B, sndBlock z j ≤ 0
  · exact Or.inl hneg
  · push Not at hneg; rcases hneg with ⟨j₀, hj₀⟩; have : Nonempty B := ⟨j₀⟩
    obtain ⟨j, _, hj_max⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := B))
      (fun k ↦ sndBlock z k)
    have hle : ∀ k : B, sndBlock z k ≤ sndBlock z j := fun k ↦ by
      rw [← hj_max]; exact Finset.le_sup' (fun k' ↦ sndBlock z k') (Finset.mem_univ k)
    exact Or.inr ⟨j, hj₀.le.trans (hle j₀), hle⟩
private noncomputable def shearSignedMatrix (A B : Type*) (sgn : ℤ) :
    Option B → Matrix (A ⊕ₗ B) (A ⊕ₗ B) ℤ := by
  classical
  exact fun o ↦ Matrix.reindex toLex toLex (Matrix.fromBlocks 1
    (match o with
     | none => 0
     | some j => Matrix.of fun _ b ↦ if b = j then sgn else 0) 0 1)
/-- Explicit integer linear piece matrices $M_o \in \mathrm{Mat}_{A \oplus B}(\mathbb{Z})$ of
`Order.ordinalShear A B` on $C_-$ (`none`) and $C_j$ (`some j`). -/
noncomputable def shearPieceMatrix (A B : Type*) : Option B → Matrix (A ⊕ₗ B) (A ⊕ₗ B) ℤ := by
  classical
  exact fun o ↦ Matrix.reindex toLex toLex (Matrix.fromBlocks 1
    (match o with
     | none => 0
     | some j => Matrix.of fun _ b ↦ if b = j then 1 else 0) 0 1)
private lemma det_shearSignedMatrix (A B : Type*) [Fintype A] [Fintype B] (sgn : ℤ) (o : Option B) :
    (let _ := Classical.decEq (A ⊕ₗ B); (shearSignedMatrix A B sgn o).det) = 1 := by
  classical
  dsimp only
  have hcongr : ∀ d₁ d₂ : DecidableEq (A ⊕ₗ B),
      @Matrix.det (A ⊕ₗ B) d₁ inferInstance ℤ inferInstance (shearSignedMatrix A B sgn o) =
        @Matrix.det (A ⊕ₗ B) d₂ inferInstance ℤ inferInstance (shearSignedMatrix A B sgn o) :=
    fun d₁ d₂ ↦ by rw [Subsingleton.elim d₁ d₂]
  rw [hcongr (Classical.decEq (A ⊕ₗ B)) inferInstance]; dsimp only [shearSignedMatrix]
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
    mul_one]
/-- Every linear piece matrix `Order.shearPieceMatrix A B o` has determinant $1$. -/
theorem det_shearPieceMatrix (A B : Type*) [Fintype A] [Fintype B] (o : Option B) :
    (let _ := Classical.decEq (A ⊕ₗ B); (shearPieceMatrix A B o).det) = 1 :=
  det_shearSignedMatrix A B 1 o
private lemma norm_posPart_of_mem_shearNegCone {A B : Type*} [Fintype B] {z : (A ⊕ₗ B) → ℝ}
    (hz : z ∈ shearNegCone A B) : ‖posPart (sndBlock z)‖ = 0 := by
  rw [show posPart (sndBlock z) = 0 from funext fun j ↦ max_eq_right (hz j), norm_zero]
private lemma norm_posPart_of_mem_shearMaxCone {A B : Type*} [Fintype B] {j : B}
    {z : (A ⊕ₗ B) → ℝ} (hz : z ∈ shearMaxCone A B j) : ‖posPart (sndBlock z)‖ = sndBlock z j := by
  have : Nonempty B := ⟨j⟩
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hz.1).mpr fun k ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (posPart_nonneg _ k), posPart_apply]; exact max_le (hz.2 k) hz.1
  · have h := norm_le_pi_norm (posPart (sndBlock z)) j
    rwa [Real.norm_of_nonneg (posPart_nonneg _ j), posPart_apply, max_eq_left hz.1] at h
private lemma isPiecewiseUnimodular_shearSigned (A B : Type*) [Fintype A] [Fintype B] (sgn : ℤ) :
    IsPiecewiseUnimodular (fun z : (A ⊕ₗ B) → ℝ ↦
      ordinalPair (fstBlock z + fun _ ↦ (sgn : ℝ) * ‖posPart (sndBlock z)‖) (sndBlock z)) := by
  let N : ℕ := Fintype.card (Option B)
  let e : Fin N ≃ Option B := (Fintype.equivFin (Option B)).symm
  let C : Option B → Set ((A ⊕ₗ B) → ℝ) := Option.elim' (shearNegCone A B) (shearMaxCone A B)
  refine ⟨Fin N, inferInstance, fun k ↦ C (e k), fun k ↦ shearSignedMatrix A B sgn (e k),
    fun k ↦ ?_, ?_, fun k ↦ ?_, fun k z hz ↦ ?_⟩
  · dsimp only; cases e k with
    | none => exact isClosedPolyhedralCone_shearNegCone A B
    | some j => exact isClosedPolyhedralCone_shearMaxCone A B j
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (iUnion_shearCones_eq_univ A B ▸ Set.mem_univ z) with ⟨o, ho⟩
    exact ⟨e.symm o, by simpa [e] using ho⟩
  · dsimp only; rw [det_shearSignedMatrix A B sgn (e k)]; exact isUnit_one
  · classical
    dsimp only at hz ⊢; funext s; rw [sum_ordinalSum]
    cases h : e k with
    | none =>
      rw [h] at hz; have h0 := norm_posPart_of_mem_shearNegCone hz
      rcases toLex.surjective s with ⟨a | b, rfl⟩
      · simp [shearSignedMatrix, h0, fstBlock_def, Matrix.one_apply]
      · simp [shearSignedMatrix, sndBlock_def, Matrix.one_apply]
    | some j =>
      rw [h] at hz; have hj := norm_posPart_of_mem_shearMaxCone hz
      rcases toLex.surjective s with ⟨a | b, rfl⟩
      · rw [hj]; simp [shearSignedMatrix, fstBlock_def, sndBlock_def, Matrix.one_apply]
      · simp [shearSignedMatrix, sndBlock_def, Matrix.one_apply]
/-- The shear map `Order.ordinalShear A B` is piecewise unimodular. -/
theorem isPiecewiseUnimodular_ordinalShear (A B : Type*) [Fintype A] [Fintype B] :
    IsPiecewiseUnimodular (ordinalShear A B) := by
  simpa only [Int.cast_one, one_mul, ← ordinalShear_def] using
    isPiecewiseUnimodular_shearSigned A B 1
/-- The inverse shear map `Order.ordinalShearInv A B` is piecewise unimodular. -/
theorem isPiecewiseUnimodular_ordinalShearInv (A B : Type*) [Fintype A] [Fintype B] :
    IsPiecewiseUnimodular (ordinalShearInv A B) := by
  have hfun : (fun z : (A ⊕ₗ B) → ℝ ↦
      ordinalPair (fstBlock z + fun _ ↦ ((-1 : ℤ) : ℝ) * ‖posPart (sndBlock z)‖) (sndBlock z)) =
      ordinalShearInv A B := by
    funext z s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;>
      simp [ordinalShearInv_def, sub_eq_add_neg]
  exact hfun ▸ isPiecewiseUnimodular_shearSigned A B (-1)
/-- Explicit integer-lattice bijection $\mathbb{Z}^{A \oplus B} \simeq \mathbb{Z}^{A \oplus B}$
induced by `Order.ordinalShear A B` and `Order.ordinalShearInv A B`. -/
def ordinalShearIntEquiv (A B : Type*) [Fintype B] : ((A ⊕ₗ B) → ℤ) ≃ ((A ⊕ₗ B) → ℤ) where
  toFun z := ordinalPair
    (fstBlock z + fun _ ↦ ((Finset.univ.sup fun b : B ↦ (sndBlock z b).toNat : ℕ) : ℤ)) (sndBlock z)
  invFun z := ordinalPair
    (fstBlock z - fun _ ↦ ((Finset.univ.sup fun b : B ↦ (sndBlock z b).toNat : ℕ) : ℤ)) (sndBlock z)
  left_inv z := by simp
  right_inv z := by simp
private lemma natCast_sup_toNat_eq_norm_posPart {B : Type*} [Fintype B] (y : B → ℤ) :
    (((Finset.univ.sup fun b : B ↦ (y b).toNat : ℕ) : ℝ)) =
      ‖posPart (LatticePolytope.intCast y)‖ := by
  by_cases hB : Nonempty B
  · rw [norm_posPart_eq_sup', ← Finset.sup'_eq_sup Finset.univ_nonempty]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun b hb ↦ ?_)
    · obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := B))
        (fun b ↦ (y b).toNat)
      rw [heq]; refine le_trans ?_ (Finset.le_sup' (fun k ↦ max (LatticePolytope.intCast y k) 0) hb)
      rcases le_or_gt 0 (y b) with hyb | hyb
      · rw [LatticePolytope.intCast_apply, max_eq_left (by exact_mod_cast hyb)]
        exact_mod_cast (Int.toNat_of_nonneg hyb).le
      · rw [Int.toNat_of_nonpos hyb.le, Nat.cast_zero]; exact le_max_right _ _
    · have hle : (((y b).toNat : ℕ) : ℝ) ≤
          ((Finset.univ.sup' Finset.univ_nonempty (fun k : B ↦ (y k).toNat) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.le_sup' (fun k : B ↦ (y k).toNat) hb)
      refine max_le ?_ (Nat.cast_nonneg _); rcases le_or_gt 0 (y b) with hyb | hyb
      · have hcast : (y b : ℝ) = (((y b).toNat : ℕ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hyb).symm
        rw [LatticePolytope.intCast_apply, hcast]; exact hle
      · rw [LatticePolytope.intCast_apply]
        exact (show (y b : ℝ) < 0 by exact_mod_cast hyb).le.trans (Nat.cast_nonneg _)
  · have : IsEmpty B := not_nonempty_iff.mp hB; simp
/-- `Order.ordinalShearIntEquiv A B` commutes with `LatticePolytope.intCast`. -/
theorem intCast_ordinalShearIntEquiv (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℤ) :
    LatticePolytope.intCast (ordinalShearIntEquiv A B z) =
      ordinalShear A B (LatticePolytope.intCast z) := by
  funext s
  have hsnd : sndBlock (LatticePolytope.intCast z) = LatticePolytope.intCast (sndBlock z) := rfl
  rcases toLex.surjective s with ⟨a | b, rfl⟩
  · simp [ordinalShearIntEquiv, ordinalShear_def, fstBlock_def, hsnd,
      ← natCast_sup_toNat_eq_norm_posPart]
  · rfl
/-- `(Order.ordinalShearIntEquiv A B).symm` commutes with `LatticePolytope.intCast`. -/
theorem intCast_ordinalShearIntEquiv_symm (A B : Type*) [Fintype B] (z : (A ⊕ₗ B) → ℤ) :
    LatticePolytope.intCast ((ordinalShearIntEquiv A B).symm z) =
      ordinalShearInv A B (LatticePolytope.intCast z) := by
  funext s
  have hsnd : sndBlock (LatticePolytope.intCast z) = LatticePolytope.intCast (sndBlock z) := rfl
  rcases toLex.surjective s with ⟨a | b, rfl⟩
  · simp [ordinalShearIntEquiv, ordinalShearInv_def, fstBlock_def, hsnd,
      ← natCast_sup_toNat_eq_norm_posPart]
  · rfl
/-- Integer dilation scale additivity under `Order.ordinalShearIntEquiv`. -/
theorem preorderIntScale_ordinalShearIntEquiv {A B : Type*} [Preorder A] [Preorder B]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (z : (A ⊕ₗ B) → ℤ) :
    preorderIntScale (A ⊕ₗ B) (ordinalShearIntEquiv A B z) =
      preorderIntScale A (fstBlock z) + preorderIntScale B (sndBlock z) := by
  have hfst : fstBlock (LatticePolytope.intCast z) = LatticePolytope.intCast (fstBlock z) := rfl
  have hsnd : sndBlock (LatticePolytope.intCast z) = LatticePolytope.intCast (sndBlock z) := rfl
  exact Nat.cast_injective (R := ℝ) (by
    rw [coe_preorderIntScale, intCast_ordinalShearIntEquiv, preorderGauge_ordinalShear, hfst, hsnd,
      Nat.cast_add, ← coe_preorderIntScale A, ← coe_preorderIntScale B])
end PiecewiseUnimodular

/-! ### Free-sum sublevel sets and Theorem 1.2 -/

section GeometricTheorem
private lemma exists_gauge_smul_mem {E : Type*} [Preorder E] [Finite E] [Nonempty E] (x : E → ℝ) :
    ∃ p ∈ polarPreorderPolytope E, preorderGauge E x • p = x := by
  rcases (preorderGauge_nonneg E x).eq_or_lt with hr_eq | hr_pos
  · exact ⟨0, zero_mem_polarPreorderPolytope E,
      by rw [← hr_eq, zero_smul, (preorderGauge_eq_zero_iff E).mp hr_eq.symm]⟩
  · refine ⟨(preorderGauge E x)⁻¹ • x, (mem_polarPreorderPolytope_iff_preorderGauge_le_one E).mpr
      ?_, smul_inv_smul₀ hr_pos.ne' _⟩
    rw [preorderGauge_smul_of_nonneg E (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
private lemma preorderGauge_comb_le {E : Type*} [Preorder E] [Finite E] [Nonempty E]
    {x y : E → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    preorderGauge E (a • x + b • y) ≤ a * preorderGauge E x + b * preorderGauge E y := by
  have habs : Absorbent ℝ (polarPreorderPolytope E) :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (zero_mem_interior_polarPreorderPolytope E))
  rw [preorderGauge_eq_gauge, ← preorderGauge_smul_of_nonneg E ha,
    ← preorderGauge_smul_of_nonneg E hb, preorderGauge_eq_gauge, preorderGauge_eq_gauge]
  exact gauge_add_le (convex_polarPreorderPolytope E) habs _ _
private lemma mem_freeSum_polarPreorderPolytope_iff {A B : Type*} [Preorder A] [Preorder B]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] {z : (A ⊕ₗ B) → ℝ} :
    z ∈ freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) ↔
      preorderGauge A (fstBlock z) + preorderGauge B (sndBlock z) ≤ 1 := by
  refine ⟨?_, fun hle ↦ ?_⟩
  · have hgen : ({ordinalPair x 0 | x ∈ polarPreorderPolytope A} ∪
        {ordinalPair 0 y | y ∈ polarPreorderPolytope B}) ⊆
        {w : (A ⊕ₗ B) → ℝ | preorderGauge A (fstBlock w) + preorderGauge B (sndBlock w) ≤ 1} := by
      rintro w (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · simpa using (mem_polarPreorderPolytope_iff_preorderGauge_le_one A).mp hx
      · simpa using (mem_polarPreorderPolytope_iff_preorderGauge_le_one B).mp hy
    have hconv : Convex ℝ
        {w : (A ⊕ₗ B) → ℝ | preorderGauge A (fstBlock w) + preorderGauge B (sndBlock w) ≤ 1} := by
      intro u hu v hv a b ha hb hab
      change preorderGauge A (a • fstBlock u + b • fstBlock v) +
        preorderGauge B (a • sndBlock u + b • sndBlock v) ≤ 1
      change preorderGauge A (fstBlock u) + preorderGauge B (sndBlock u) ≤ 1 at hu
      change preorderGauge A (fstBlock v) + preorderGauge B (sndBlock v) ≤ 1 at hv
      have hA := preorderGauge_comb_le (x := fstBlock u) (y := fstBlock v) ha hb
      have hB := preorderGauge_comb_le (x := sndBlock u) (y := sndBlock v) ha hb
      nlinarith
    rw [freeSum_def]; exact fun hz ↦ convexHull_min hgen hconv hz
  · rcases exists_gauge_smul_mem (fstBlock z) with ⟨p, hp, hrp⟩
    rcases exists_gauge_smul_mem (sndBlock z) with ⟨q, hq, hsq⟩
    set r := preorderGauge A (fstBlock z); set s := preorderGauge B (sndBlock z)
    let w : Fin 3 → ℝ := ![r, s, 1 - r - s]
    let pts : Fin 3 → ((A ⊕ₗ B) → ℝ) := ![ordinalPair p 0, ordinalPair 0 q, 0]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i
      · exact preorderGauge_nonneg A (fstBlock z)
      · exact preorderGauge_nonneg B (sndBlock z)
      · dsimp only [w]; change 0 ≤ 1 - r - s; linarith
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      rw [Fin.sum_univ_three]; simp [w]
    have hpts : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈
        freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) := by
      intro i _; fin_cases i
      · exact inl_mem_freeSum hp
      · exact inr_mem_freeSum hq
      · exact zero_mem_freeSum (Or.inl (zero_mem_polarPreorderPolytope A))
    have hcomb_eq : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • pts i = z := by
      simp [Fin.sum_univ_three, w, pts, ← ordinalPair_smul, ← ordinalPair_add, hrp, hsq]
    exact hcomb_eq ▸ (convex_freeSum _ _).sum_mem hw_nonneg hw_sum hpts

/-- Sublevel-set characterization of nonnegative dilates of $\mathcal{R}_A^\vee \oplus
\mathcal{R}_B^\vee$. -/
theorem smul_freeSum_polarPreorderPolytope_eq_sublevel (A B : Type*) [Preorder A] [Preorder B]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] {m : ℝ} (hm : 0 ≤ m) :
    m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) =
      {z : (A ⊕ₗ B) → ℝ | preorderGauge A (fstBlock z) + preorderGauge B (sndBlock z) ≤ m} := by
  ext z
  change z ∈ m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) ↔
    preorderGauge A (fstBlock z) + preorderGauge B (sndBlock z) ≤ m
  rcases hm.eq_or_lt with rfl | hpos
  · refine ⟨?_, fun hle ↦ ?_⟩
    · rintro ⟨u, _, h0⟩; have hz0 : z = 0 := by simpa using h0.symm
      subst hz0; change preorderGauge A 0 + preorderGauge B 0 ≤ 0; simp
    · have hf : preorderGauge A (fstBlock z) = 0 :=
        le_antisymm (by linarith [preorderGauge_nonneg B (sndBlock z)]) (preorderGauge_nonneg A _)
      have hs : preorderGauge B (sndBlock z) = 0 :=
        le_antisymm (by linarith [preorderGauge_nonneg A (fstBlock z)]) (preorderGauge_nonneg B _)
      have hz0 : z = 0 := by
        rw [← ordinalPair_fstBlock_sndBlock z, (preorderGauge_eq_zero_iff A).mp hf,
          (preorderGauge_eq_zero_iff B).mp hs, ordinalPair_zero]
      subst hz0
      exact ⟨0, zero_mem_freeSum (Or.inl (zero_mem_polarPreorderPolytope A)),
        zero_smul ℝ 0⟩
  · have hfst : fstBlock (m⁻¹ • z) = m⁻¹ • fstBlock z := rfl
    have hsnd : sndBlock (m⁻¹ • z) = m⁻¹ • sndBlock z := rfl
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', mem_freeSum_polarPreorderPolytope_iff,
      hfst, hsnd, preorderGauge_smul_of_nonneg A (inv_nonneg.mpr hm),
      preorderGauge_smul_of_nonneg B (inv_nonneg.mpr hm), ← mul_add, inv_mul_le_iff₀ hpos, mul_one]
/-- Geometric dilation correspondence: $\Phi(m(\mathcal{R}_A^\vee \oplus \mathcal{R}_B^\vee)) =
m \mathcal{R}_{A \oplus B}^\vee$ for $m \ge 0$. -/
theorem image_ordinalShear_smul_freeSum (A B : Type*) [Preorder A] [Preorder B]
    [Finite A] [Fintype B] [Nonempty A] [Nonempty B] {m : ℝ} (hm : 0 ≤ m) :
    ordinalShearHomeomorph A B ''
        (m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B)) =
      m • polarPreorderPolytope (A ⊕ₗ B) := by
  have := Fintype.ofFinite A; ext w
  have himg : w ∈ ordinalShearHomeomorph A B ''
      (m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B)) ↔
      ordinalShearInv A B w ∈
        m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) :=
    ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu,
     fun hw ↦ ⟨ordinalShearInv A B w, hw, ordinalShear_ordinalShearInv A B w⟩⟩
  rw [himg, smul_freeSum_polarPreorderPolytope_eq_sublevel A B hm,
    smul_polarPreorderPolytope_eq_sublevel (A ⊕ₗ B) hm]
  change preorderGauge A (fstBlock (ordinalShearInv A B w)) +
      preorderGauge B (sndBlock (ordinalShearInv A B w)) ≤ m ↔
    preorderGauge (A ⊕ₗ B) w ≤ m
  rw [← preorderGauge_ordinalShear (ordinalShearInv A B w), ordinalShear_ordinalShearInv]
/-- Unit-scale correspondence $\Phi(\mathcal{R}_A^\vee \oplus \mathcal{R}_B^\vee) =
\mathcal{R}_{A \oplus B}^\vee$. -/
theorem image_ordinalShear_freeSum (A B : Type*) [Preorder A] [Preorder B]
    [Finite A] [Fintype B] [Nonempty A] [Nonempty B] :
    ordinalShearHomeomorph A B ''
        freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) =
      polarPreorderPolytope (A ⊕ₗ B) := by
  simpa only [one_smul] using image_ordinalShear_smul_freeSum A B zero_le_one
/-- Lattice-point bijection between $m(\mathcal{R}_A^\vee \oplus \mathcal{R}_B^\vee) \cap
\mathbb{Z}^{A \oplus B}$ and $m \mathcal{R}_{A \oplus B}^\vee \cap \mathbb{Z}^{A \oplus B}$ for
$m \ge 0$. -/
noncomputable def ordinalShearLatticeDilationEquiv (A B : Type*) [Preorder A] [Preorder B]
    [Finite A] [Fintype B] [Nonempty A] [Nonempty B] {m : ℝ} (hm : 0 ≤ m) :
    {z : (A ⊕ₗ B) → ℤ // LatticePolytope.intCast z ∈
      m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B)} ≃
    {w : (A ⊕ₗ B) → ℤ // LatticePolytope.intCast w ∈ m • polarPreorderPolytope (A ⊕ₗ B)} where
  toFun z := ⟨ordinalShearIntEquiv A B z.1, by
    rw [intCast_ordinalShearIntEquiv, ← image_ordinalShear_smul_freeSum A B hm]
    exact ⟨LatticePolytope.intCast z.1, z.2, rfl⟩⟩
  invFun w := ⟨(ordinalShearIntEquiv A B).symm w.1, by
    have hw : LatticePolytope.intCast w.1 ∈ ordinalShearHomeomorph A B ''
        (m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B)) :=
      (image_ordinalShear_smul_freeSum A B hm).symm ▸ w.2
    rcases hw with ⟨u, hu, huw⟩
    have hu_eq : u = ordinalShearInv A B (LatticePolytope.intCast w.1) := by
      rw [← huw, ordinalShearHomeomorph_apply, ordinalShearInv_ordinalShear]
    rwa [intCast_ordinalShearIntEquiv_symm, ← hu_eq]⟩
  left_inv z := Subtype.ext ((ordinalShearIntEquiv A B).left_inv z.1)
  right_inv w := Subtype.ext ((ordinalShearIntEquiv A B).right_inv w.1)
/-- Bundled statement of the geometric ordinal-sum shear theorem. -/
theorem ordinalShear_geometric (A B : Type*) [Preorder A] [Preorder B]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (∀ c : ℝ, 0 ≤ c → ∀ z, ordinalShear A B (c • z) = c • ordinalShear A B z) ∧
      IsPiecewiseUnimodular (ordinalShear A B) ∧
      IsPiecewiseUnimodular (ordinalShearInv A B) ∧
      Continuous (ordinalShear A B) ∧ Continuous (ordinalShearInv A B) ∧
      Function.LeftInverse (ordinalShearInv A B) (ordinalShear A B) ∧
      Function.RightInverse (ordinalShearInv A B) (ordinalShear A B) ∧
      (∀ m : ℝ, 0 ≤ m → ordinalShear A B ''
        (m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B)) =
          m • polarPreorderPolytope (A ⊕ₗ B)) ∧
      (∀ m : ℝ, 0 ≤ m → ∀ z : (A ⊕ₗ B) → ℤ,
        LatticePolytope.intCast z ∈
            m • freeSum (polarPreorderPolytope A) (polarPreorderPolytope B) ↔
          LatticePolytope.intCast (ordinalShearIntEquiv A B z) ∈
            m • polarPreorderPolytope (A ⊕ₗ B)) := by
  refine ⟨fun _ hc z ↦ ordinalShear_smul_of_nonneg A B hc z,
    isPiecewiseUnimodular_ordinalShear A B, isPiecewiseUnimodular_ordinalShearInv A B,
    continuous_ordinalShear A B, continuous_ordinalShearInv A B,
    ordinalShearInv_ordinalShear A B, ordinalShear_ordinalShearInv A B,
    fun _ hm ↦ image_ordinalShear_smul_freeSum A B hm, fun _ hm z ↦ ⟨fun hz ↦
      ((ordinalShearLatticeDilationEquiv A B hm) ⟨z, hz⟩).2, fun hw ↦ ?_⟩⟩
  have hpre := ((ordinalShearLatticeDilationEquiv A B hm).symm ⟨ordinalShearIntEquiv A B z, hw⟩).2
  simpa only [ordinalShearLatticeDilationEquiv, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply] using hpre
end GeometricTheorem

/-! ### Relation to dual combinatorial mutation -/

section CombinatorialMutation
/-- An integer vector $w \in \mathbb{Z}^I$ is primitive if $w \ne 0$ and $w = k u$ implies
$|k| \le 1$. -/
def IsPrimitiveIntVec {I : Type*} (w : I → ℤ) : Prop :=
  w ≠ 0 ∧ ∀ (k : ℤ) (u : I → ℤ), w = k • u → |k| ≤ 1
/-- Definitional characterization of `Order.IsPrimitiveIntVec`. -/
theorem isPrimitiveIntVec_def {I : Type*} (w : I → ℤ) :
    IsPrimitiveIntVec w = (w ≠ 0 ∧ ∀ (k : ℤ) (u : I → ℤ), w = k • u → |k| ≤ 1) := rfl
@[simp, grind =] lemma isPrimitiveIntVec_iff {I : Type*} {w : I → ℤ} :
    IsPrimitiveIntVec w ↔ w ≠ 0 ∧ ∀ (k : ℤ) (u : I → ℤ), w = k • u → |k| ≤ 1 := Iff.rfl
/-- Dual combinatorial mutation $\varphi_{w, F}(z) = z - (\inf_{v \in F} \langle z, v \rangle) w$.
-/
noncomputable def dualMutationMap {I : Type*} [Fintype I] (w : I → ℤ) (F : Set (I → ℝ))
    (z : I → ℝ) : I → ℝ :=
  z - (sInf ((fun v ↦ ∑ i : I, z i * v i) '' F)) • LatticePolytope.intCast w
/-- Definitional characterization of `Order.dualMutationMap`. -/
theorem dualMutationMap_def {I : Type*} [Fintype I] (w : I → ℤ) (F : Set (I → ℝ)) (z : I → ℝ) :
    dualMutationMap w F z =
      z - (sInf ((fun v ↦ ∑ i : I, z i * v i) '' F)) • LatticePolytope.intCast w := rfl
/-- Mutation weight vector $w = (\mathbf{1}_A, 0) \in \mathbb{Z}^{A \oplus B}$. -/
def mutationWeightVec (A B : Type*) : (A ⊕ₗ B) → ℤ := ordinalPair (fun _ ↦ 1) 0
/-- Definitional characterization of `Order.mutationWeightVec`. -/
theorem mutationWeightVec_def (A B : Type*) :
    mutationWeightVec A B = ordinalPair (fun _ ↦ 1) 0 := rfl
/-- Mutation factor polytope $F = \mathrm{conv}(\{0\} \cup \{(0, -e_j) : j \in B\})$. -/
noncomputable def mutationFactorPolytope (A B : Type*) : Set ((A ⊕ₗ B) → ℝ) :=
  convexHull ℝ ({0} ∪ {v | ∃ j : B, v = ordinalPair 0 (negBasisVec j)})
/-- Definitional characterization of `Order.mutationFactorPolytope`. -/
theorem mutationFactorPolytope_def (A B : Type*) :
    mutationFactorPolytope A B =
      convexHull ℝ ({0} ∪ {v | ∃ j : B, v = ordinalPair 0 (negBasisVec j)}) := rfl
/-- Whenever $A$ is nonempty, `Order.mutationWeightVec A B` is a primitive integer vector. -/
theorem isPrimitiveIntVec_mutationWeightVec (A B : Type*) [Nonempty A] :
    IsPrimitiveIntVec (mutationWeightVec A B) := by
  rcases ‹Nonempty A› with ⟨a₀⟩
  refine ⟨fun h0 ↦ by have := congrFun h0 (Sum.inlₗ a₀); simp [mutationWeightVec] at this,
    fun k u hku ↦ ?_⟩
  have ha₀ : (1 : ℤ) = k * u (Sum.inlₗ a₀) := by
    simpa [mutationWeightVec, Pi.smul_apply] using congrFun hku (Sum.inlₗ a₀)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ha₀.symm with rfl | rfl <;> norm_num
/-- Every point of `Order.mutationFactorPolytope A B` lies in $w^\perp$. -/
theorem mutationFactorPolytope_orthogonal (A B : Type*) [Fintype A] [Fintype B]
    {v : (A ⊕ₗ B) → ℝ} (hv : v ∈ mutationFactorPolytope A B) :
    ∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s * v s = 0 := by
  have hgen : ({0} ∪ {v | ∃ j : B, v = ordinalPair (0 : A → ℝ) (negBasisVec j)}) ⊆
      {u : (A ⊕ₗ B) → ℝ |
        ∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s * u s = 0} := by
    rintro u (rfl | ⟨j, rfl⟩)
    · simp
    · simp [sum_ordinalSum, mutationWeightVec, LatticePolytope.intCast_apply]
  have hconv : Convex ℝ {u : (A ⊕ₗ B) → ℝ |
      ∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s * u s = 0} := by
    intro x hx y hy a b _ _ _
    change ∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s * (a * x s + b * y s) = 0
    have hlin : (∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s *
        (a * x s + b * y s)) =
        a * (∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s * x s) +
          b * (∑ s : A ⊕ₗ B, LatticePolytope.intCast (mutationWeightVec A B) s * y s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hlin, show ∑ s, LatticePolytope.intCast (mutationWeightVec A B) s * x s = 0 from hx,
      show ∑ s, LatticePolytope.intCast (mutationWeightVec A B) s * y s = 0 from hy]; ring
  exact convexHull_min hgen hconv hv
/-- `Order.mutationFactorPolytope A B` is a nonempty lattice polytope generated by an explicit
`Finset` of integer vectors in $\mathbb{Z}^{A \oplus B}$. -/
theorem exists_finset_mutationFactorPolytope (A B : Type*) [Finite B] :
    ∃ S : Finset ((A ⊕ₗ B) → ℤ), S.Nonempty ∧
      mutationFactorPolytope A B =
        convexHull ℝ (LatticePolytope.intCast '' (S : Set ((A ⊕ₗ B) → ℤ))) := by
  classical
  have := Fintype.ofFinite B
  let S : Finset ((A ⊕ₗ B) → ℤ) := insert 0 (Finset.univ.image fun j : B ↦
    ordinalPair (0 : A → ℤ) (-Set.indicator ({j} : Set B) (1 : B → ℤ)))
  refine ⟨S, ⟨0, Finset.mem_insert_self 0 _⟩, ?_⟩
  rw [mutationFactorPolytope_def]; congr 1; ext v
  simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.image_insert_eq, LatticePolytope.intCast_zero, Set.singleton_union, Set.mem_insert_iff,
    Set.mem_image, Set.mem_range, exists_exists_eq_and]
  have hcast_gen : ∀ j : B, LatticePolytope.intCast
      (ordinalPair (0 : A → ℤ) (-Set.indicator ({j} : Set B) (1 : B → ℤ))) =
      ordinalPair (0 : A → ℝ) (negBasisVec j) := fun j ↦ by
    funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩
    · simp [LatticePolytope.intCast_apply]
    · by_cases hbj : b = j <;>
        simp [ordinalPair_inrₗ, LatticePolytope.intCast_apply, negBasisVec_def, hbj]
  simp_rw [hcast_gen]
  exact or_congr_right ⟨fun ⟨j, hv⟩ ↦ ⟨j, hv.symm⟩, fun ⟨j, hv⟩ ↦ ⟨j, hv.symm⟩⟩
/-- Minimum inner product against `Order.mutationFactorPolytope A B`:
$\inf_{v \in F} \langle z, v \rangle = -\|(z|_B)_+\|_\infty$. -/
theorem csInf_inner_mutationFactorPolytope (A B : Type*) [Fintype A] [Fintype B]
    (z : (A ⊕ₗ B) → ℝ) :
    sInf ((fun v ↦ ∑ s : A ⊕ₗ B, z s * v s) '' mutationFactorPolytope A B) =
      -‖posPart (sndBlock z)‖ := by
  let φ : ((A ⊕ₗ B) → ℝ) → ℝ := fun v ↦ ∑ s : A ⊕ₗ B, z s * v s
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_gen : ∀ j : B, φ (ordinalPair 0 (negBasisVec j)) = -sndBlock z j := fun j ↦ by
    simp only [φ, sum_ordinalSum, ordinalPair_inlₗ, ordinalPair_inrₗ, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp [sndBlock_def]
    · intro b _ hbj; simp [negBasisVec_apply_of_ne hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h0F : (0 : (A ⊕ₗ B) → ℝ) ∈ mutationFactorPolytope A B := subset_convexHull ℝ _ (Or.inl rfl)
  have hlower : ∀ v ∈ mutationFactorPolytope A B, -‖posPart (sndBlock z)‖ ≤ φ v := by
    have hgen : ({0} ∪ {v | ∃ j : B, v = ordinalPair (0 : A → ℝ) (negBasisVec j)}) ⊆
        {v | -‖posPart (sndBlock z)‖ ≤ φ v} := by
      rintro v (rfl | ⟨j, rfl⟩)
      · simp [hφ0, norm_nonneg]
      · change -‖posPart (sndBlock z)‖ ≤ φ (ordinalPair 0 (negBasisVec j))
        rw [hφ_gen j, neg_le_neg_iff]
        exact (le_posPart (sndBlock z) j).trans (by
          simpa only [Real.norm_of_nonneg (posPart_nonneg _ j)] using
            norm_le_pi_norm (posPart (sndBlock z)) j)
    have hconv : Convex ℝ {v | -‖posPart (sndBlock z)‖ ≤ φ v} := fun x hx y hy a b ha hb hab ↦ by
      change -‖posPart (sndBlock z)‖ ≤ φ (a • x + b • y)
      have hlin : φ (a • x + b • y) = a * φ x + b * φ y := by
        simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hax := mul_le_mul_of_nonneg_left (show -‖posPart (sndBlock z)‖ ≤ φ x from hx) ha
      have hby := mul_le_mul_of_nonneg_left (show -‖posPart (sndBlock z)‖ ≤ φ y from hy) hb
      have h1 : (a + b) * (-‖posPart (sndBlock z)‖) = -‖posPart (sndBlock z)‖ := by
        rw [hab, one_mul]
      rw [hlin]; linarith
    exact convexHull_min hgen hconv
  have hbdd : BddBelow (φ '' mutationFactorPolytope A B) :=
    ⟨-‖posPart (sndBlock z)‖, by rintro _ ⟨v, hv, rfl⟩; exact hlower v hv⟩
  refine le_antisymm ?_ (le_csInf ⟨φ 0, ⟨0, h0F, rfl⟩⟩
    (by rintro _ ⟨v, hv, rfl⟩; exact hlower v hv))
  by_cases hneg : ∀ j : B, sndBlock z j ≤ 0
  · rw [norm_posPart_of_mem_shearNegCone hneg, neg_zero, ← hφ0]; exact csInf_le hbdd ⟨0, h0F, rfl⟩
  · push Not at hneg; rcases hneg with ⟨j₀, hj₀⟩; have : Nonempty B := ⟨j₀⟩
    obtain ⟨j, _, hj_max⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := B))
      (fun k ↦ sndBlock z k)
    have hle : ∀ k : B, sndBlock z k ≤ sndBlock z j := fun k ↦ by
      rw [← hj_max]; exact Finset.le_sup' (fun k' ↦ sndBlock z k') (Finset.mem_univ k)
    rw [norm_posPart_of_mem_shearMaxCone ⟨hj₀.le.trans (hle j₀), hle⟩, ← hφ_gen j]
    exact csInf_le hbdd ⟨ordinalPair 0 (negBasisVec j), subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩),
      rfl⟩
/-- The dual combinatorial mutation $\varphi_{w, F}$ equals `Order.ordinalShear A B`. -/
theorem dualMutationMap_eq_ordinalShear (A B : Type*) [Fintype A] [Fintype B] (z : (A ⊕ₗ B) → ℝ) :
    dualMutationMap (mutationWeightVec A B) (mutationFactorPolytope A B) z =
      ordinalShear A B z := by
  rw [dualMutationMap_def, csInf_inner_mutationFactorPolytope]
  funext s; rcases toLex.surjective s with ⟨a | b, rfl⟩ <;>
    simp [ordinalShear_def, mutationWeightVec, fstBlock_def, sndBlock_def,
      LatticePolytope.intCast_apply]
/-- Convexity of the dual-mutation image of $\mathcal{R}_A^\vee \oplus \mathcal{R}_B^\vee$. -/
theorem convex_image_dualMutationMap_freeSum (A B : Type*) [Preorder A] [Preorder B]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    Convex ℝ (dualMutationMap (mutationWeightVec A B) (mutationFactorPolytope A B) ''
      freeSum (polarPreorderPolytope A) (polarPreorderPolytope B)) := by
  rw [funext (dualMutationMap_eq_ordinalShear A B),
    show ordinalShear A B = ⇑(ordinalShearHomeomorph A B) from rfl, image_ordinalShear_freeSum]
  exact convex_polarPreorderPolytope (A ⊕ₗ B)
end CombinatorialMutation
end Papers.arxiv_2609_28507
