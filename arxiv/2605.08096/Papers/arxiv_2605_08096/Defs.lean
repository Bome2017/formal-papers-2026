module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Srdjan Stefanović, "Additive
   preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
   $C^\ast$-algebras", arXiv:2605.08096, https://arxiv.org/abs/2605.08096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma and Srdjan Stefanović,
"Additive preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
C*-algebras", arXiv:2605.08096 (v1), https://arxiv.org/abs/2605.08096.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_08096/README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.FiniteDimensional
public import PaperLib.Analysis.CStarAlgebra.StrongBirkhoff
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Preliminaries, Block Matrix Algebras, and Strong Birkhoff--James Preservers

This module develops the foundational definitions and structural lemmas needed for the
classification of additive preservers of mutual strong Birkhoff--James orthogonality on
finite-dimensional complex $C^*$-algebras (`arXiv:2605.08096v1`):

* Strong and mutual strong Birkhoff--James orthogonality preservers (`PreservesStrongBJ`,
  `PreservesMutualStrongBJ`) and their invariance under positive real scaling, unitary left/right
  multiplication, isometric ring equivalences, and $*$-algebra equivalences.
* Classification of minimal two-sided ideals (`TwoSidedIdeal` atoms) in finite Artin--Wedderburn
  block matrix decompositions $\prod_{j=1}^k M_{n_j}(\mathbb{C})$ and dimension preservation under
  ideal permutations.
* The conjugate-linear involution $J$ associated with an orthonormal basis (satisfying
  $J X J = \overline{X}$ for the standard basis of $\mathbb{C}^n$), the Stampfli--Magajna--
  Bhatia--Šemrl characterization on $M_n(\mathbb{C})$, and the rank-one outer product `ketBra`
  ($x \otimes y = x y^*$) with its algebraic, rank, and $\ell^2$-operator norm API.
* Block-diagonal invertibility and `blockRank` characterizations, block-permutation
  $*$-isomorphisms `blockPermStarAlgEquiv`, coordinatewise complex-conjugation involutions
  `blockDagger`, and the sufficiency lemma for the standard preserver form.

## Main declarations

* `PreservesStrongBJ`, `PreservesMutualStrongBJ`,
  `PreservesStrongBJ.preservesMutualStrongBJ`: strong and mutual strong
  Birkhoff--James orthogonality preservers and their basic invariance lemmas.
* `piMatrixMinimalIdeal`, `isAtom_piMatrixMinimalIdeal`,
  `existsUnique_eq_piMatrixMinimalIdeal_of_isAtom`,
  `minimalIdealEquivFin`, `finrank_minimalIdeal_eq_iff`: minimal
  two-sided ideals of finite products of complex matrix algebras and their complex dimensions.
* `conjBasisInvolution`, `conjBasisInvolution_basisFun_apply`,
  `conjBasisInvolution_toEuclideanLin_conjBasisInvolution`: conjugate-linear basis
  involution $J$ satisfying $J X J = \overline{X}$.
* `isStrongBirkhoffOrthogonal_iff_exists_unit_mulVec`: Stampfli--Magajna--Bhatia--Šemrl
  criterion on $M_n(\mathbb{C})$.
* `ketBra`, `l2_opNorm_ketBra`, `rank_ketBra_eq_one`: rank-one outer product
  $x \otimes y$ and its algebraic, rank, and $\ell^2$-operator norm properties.
* `isUnit_pi_matrix_iff`, `not_isUnit_pi_matrix_iff_exists_det_eq_zero`,
  `blockRank`, `isUnit_pi_matrix_iff_blockRank_eq_sum`: block-diagonal unit and
  rank characterizations.
* `blockPermRingEquiv`, `blockPermStarAlgEquiv`, `blockDagger`,
  `isometry_blockDagger`,
  `preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul`: block-permutation and
  block-conjugation maps and preservation of (mutual) strong Birkhoff--James orthogonality.

## Source correspondence

* Source: Bojan Kuzma and Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^*$-algebras*, `arXiv:2605.08096v1`.
* Section 1:
  `PreservesStrongBJ`, `PreservesMutualStrongBJ`,
  `PreservesStrongBJ.preservesMutualStrongBJ`, `minimalIdealEquivFin`,
  `finrank_minimalIdeal_eq_iff`, `conjBasisInvolution`,
  `conjBasisInvolution_toEuclideanLin_conjBasisInvolution`.
* Section 1, Theorem 1.1:
  `isStrongBirkhoffOrthogonal_iff_exists_unit_mulVec`.
* Section 1 & Section 3: `ketBra`, `blockRank`, `blockPermRingEquiv`,
  `blockPermStarAlgEquiv`, `blockDagger`,
  `preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08096

open CStarAlgebra Matrix

/-! ### Strong and Mutual Strong Birkhoff--James Orthogonality Preservers -/

section Preservers

section Mul

variable {A : Type*} [SeminormedAddCommGroup A] [Mul A]

/-- A map `Φ : A → A` **preserves strong Birkhoff--James orthogonality** if
`IsStrongBirkhoffOrthogonal a b` implies `IsStrongBirkhoffOrthogonal (Φ a) (Φ b)`. -/
def PreservesStrongBJ (Φ : A → A) : Prop :=
  ∀ ⦃a b : A⦄, IsStrongBirkhoffOrthogonal a b → IsStrongBirkhoffOrthogonal (Φ a) (Φ b)

/-- A map `Φ : A → A` **preserves mutual strong Birkhoff--James orthogonality** if
`IsMutualStrongBirkhoffOrthogonal a b` implies `IsMutualStrongBirkhoffOrthogonal (Φ a) (Φ b)`. -/
def PreservesMutualStrongBJ (Φ : A → A) : Prop :=
  ∀ ⦃a b : A⦄,
    IsMutualStrongBirkhoffOrthogonal a b → IsMutualStrongBirkhoffOrthogonal (Φ a) (Φ b)

/-- Definitional characterization of `PreservesStrongBJ`. -/
theorem preservesStrongBJ_def {Φ : A → A} :
    PreservesStrongBJ Φ ↔
      ∀ ⦃a b : A⦄, IsStrongBirkhoffOrthogonal a b → IsStrongBirkhoffOrthogonal (Φ a) (Φ b) :=
  Iff.rfl

@[simp, grind =]
theorem preservesStrongBJ_iff {Φ : A → A} :
    PreservesStrongBJ Φ ↔
      ∀ ⦃a b : A⦄, IsStrongBirkhoffOrthogonal a b → IsStrongBirkhoffOrthogonal (Φ a) (Φ b) :=
  Iff.rfl

/-- Definitional characterization of `PreservesMutualStrongBJ`. -/
theorem preservesMutualStrongBJ_def {Φ : A → A} :
    PreservesMutualStrongBJ Φ ↔
      ∀ ⦃a b : A⦄,
        IsMutualStrongBirkhoffOrthogonal a b → IsMutualStrongBirkhoffOrthogonal (Φ a) (Φ b) :=
  Iff.rfl

@[simp, grind =]
theorem preservesMutualStrongBJ_iff {Φ : A → A} :
    PreservesMutualStrongBJ Φ ↔
      ∀ ⦃a b : A⦄,
        IsMutualStrongBirkhoffOrthogonal a b → IsMutualStrongBirkhoffOrthogonal (Φ a) (Φ b) :=
  Iff.rfl

/-- The identity map preserves strong Birkhoff--James orthogonality. -/
theorem PreservesStrongBJ.id : PreservesStrongBJ (id : A → A) :=
  fun _ _ h ↦ h

/-- The zero map preserves strong Birkhoff--James orthogonality. -/
theorem PreservesStrongBJ.zero : PreservesStrongBJ (0 : A → A) :=
  fun _ _ _ ↦ isStrongBirkhoffOrthogonal_zero_left 0

/-- Composition of strong Birkhoff--James orthogonality preservers is a preserver. -/
theorem PreservesStrongBJ.comp {Φ Ψ : A → A} (hΦ : PreservesStrongBJ Φ)
    (hΨ : PreservesStrongBJ Ψ) : PreservesStrongBJ (Φ ∘ Ψ) :=
  fun _ _ h ↦ hΦ (hΨ h)

/-- Every map preserving strong Birkhoff--James orthogonality preserves mutual strong
Birkhoff--James orthogonality. -/
theorem PreservesStrongBJ.preservesMutualStrongBJ {Φ : A → A} (hΦ : PreservesStrongBJ Φ) :
    PreservesMutualStrongBJ Φ :=
  fun _ _ h ↦ ⟨hΦ h.1, hΦ h.2⟩

/-- The identity map preserves mutual strong Birkhoff--James orthogonality. -/
theorem PreservesMutualStrongBJ.id : PreservesMutualStrongBJ (id : A → A) :=
  fun _ _ h ↦ h

/-- The zero map preserves mutual strong Birkhoff--James orthogonality. -/
theorem PreservesMutualStrongBJ.zero : PreservesMutualStrongBJ (0 : A → A) :=
  fun _ _ _ ↦ ⟨isStrongBirkhoffOrthogonal_zero_left 0, isStrongBirkhoffOrthogonal_zero_left 0⟩

/-- Composition of mutual strong Birkhoff--James orthogonality preservers is a preserver. -/
theorem PreservesMutualStrongBJ.comp {Φ Ψ : A → A} (hΦ : PreservesMutualStrongBJ Φ)
    (hΨ : PreservesMutualStrongBJ Ψ) : PreservesMutualStrongBJ (Φ ∘ Ψ) :=
  fun _ _ h ↦ hΦ (hΨ h)

/-- An isometric ring automorphism preserves strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_ringEquiv (e : A ≃+* A) (he : Isometry e) :
    PreservesStrongBJ (e : A → A) :=
  fun _ _ h ↦ (isStrongBirkhoffOrthogonal_ringEquiv_iff e he).mpr h

/-- An isometric ring automorphism preserves mutual strong Birkhoff--James orthogonality. -/
theorem preservesMutualStrongBJ_ringEquiv (e : A ≃+* A) (he : Isometry e) :
    PreservesMutualStrongBJ (e : A → A) :=
  (preservesStrongBJ_ringEquiv e he).preservesMutualStrongBJ

/-- Conjugating a self-map by an isometric ring equivalence preserves and reflects
`PreservesStrongBJ`. -/
theorem preservesStrongBJ_ringEquiv_conj_iff {B : Type*} [SeminormedAddCommGroup B] [Mul B]
    (e : A ≃+* B) (he : Isometry e) {Φ : B → B} :
    PreservesStrongBJ (e.symm ∘ Φ ∘ e) ↔ PreservesStrongBJ Φ := by
  have he_symm : Isometry e.symm := fun y₁ y₂ ↦
    (he (e.symm y₁) (e.symm y₂)).symm.trans (by simp)
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · have ha : IsStrongBirkhoffOrthogonal (e.symm a) (e.symm b) :=
      (isStrongBirkhoffOrthogonal_ringEquiv_iff e.symm he_symm).mpr hab
    have hres := h ha
    simp only [Function.comp_apply, RingEquiv.apply_symm_apply] at hres
    exact (isStrongBirkhoffOrthogonal_ringEquiv_iff e.symm he_symm).mp hres
  · have ha : IsStrongBirkhoffOrthogonal (e a) (e b) :=
      (isStrongBirkhoffOrthogonal_ringEquiv_iff e he).mpr hab
    have hres := h ha
    simp only [Function.comp_apply]
    exact (isStrongBirkhoffOrthogonal_ringEquiv_iff e.symm he_symm).mpr hres

/-- Conjugating a self-map by an isometric ring equivalence preserves and reflects
`PreservesMutualStrongBJ`. -/
theorem preservesMutualStrongBJ_ringEquiv_conj_iff {B : Type*} [SeminormedAddCommGroup B] [Mul B]
    (e : A ≃+* B) (he : Isometry e) {Φ : B → B} :
    PreservesMutualStrongBJ (e.symm ∘ Φ ∘ e) ↔ PreservesMutualStrongBJ Φ := by
  have he_symm : Isometry e.symm := fun y₁ y₂ ↦
    (he (e.symm y₁) (e.symm y₂)).symm.trans (by simp)
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · have ha : IsMutualStrongBirkhoffOrthogonal (e.symm a) (e.symm b) :=
      (isMutualStrongBirkhoffOrthogonal_ringEquiv_iff e.symm he_symm).mpr hab
    have hres := h ha
    simp only [Function.comp_apply, RingEquiv.apply_symm_apply] at hres
    exact (isMutualStrongBirkhoffOrthogonal_ringEquiv_iff e.symm he_symm).mp hres
  · have ha : IsMutualStrongBirkhoffOrthogonal (e a) (e b) :=
      (isMutualStrongBirkhoffOrthogonal_ringEquiv_iff e he).mpr hab
    have hres := h ha
    simp only [Function.comp_apply]
    exact (isMutualStrongBirkhoffOrthogonal_ringEquiv_iff e.symm he_symm).mpr hres

end Mul

section CStarInvariance

variable {A : Type*} [CStarAlgebra A]

/-- Scaling by a positive real number preserves strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_smul_pos {γ : ℝ} (hγ : 0 < γ) :
    PreservesStrongBJ (fun a : A ↦ γ • a) :=
  fun _ _ h ↦ (isStrongBirkhoffOrthogonal_smul_pos_iff hγ hγ).mpr h

/-- Scaling the output of `Φ` by a positive real number preserves and reflects
`PreservesStrongBJ`. -/
theorem preservesStrongBJ_smul_pos_iff {γ : ℝ} (hγ : 0 < γ) {Φ : A → A} :
    PreservesStrongBJ (fun a ↦ γ • Φ a) ↔ PreservesStrongBJ Φ := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact (isStrongBirkhoffOrthogonal_smul_pos_iff hγ hγ).mp (h hab)
  · exact (isStrongBirkhoffOrthogonal_smul_pos_iff hγ hγ).mpr (h hab)

/-- Scaling by a positive real number preserves mutual strong Birkhoff--James orthogonality. -/
theorem preservesMutualStrongBJ_smul_pos {γ : ℝ} (hγ : 0 < γ) :
    PreservesMutualStrongBJ (fun a : A ↦ γ • a) :=
  (preservesStrongBJ_smul_pos hγ).preservesMutualStrongBJ

/-- Scaling the output of `Φ` by a positive real number preserves and reflects
`PreservesMutualStrongBJ`. -/
theorem preservesMutualStrongBJ_smul_pos_iff {γ : ℝ} (hγ : 0 < γ) {Φ : A → A} :
    PreservesMutualStrongBJ (fun a ↦ γ • Φ a) ↔ PreservesMutualStrongBJ Φ := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact (isMutualStrongBirkhoffOrthogonal_smul_pos_iff hγ hγ).mp (h hab)
  · exact (isMutualStrongBirkhoffOrthogonal_smul_pos_iff hγ hγ).mpr (h hab)

/-- Left multiplication by a unitary element preserves strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_unitary_mul_left (u : unitary A) :
    PreservesStrongBJ (fun a : A ↦ (u : A) * a) :=
  fun _ _ h ↦ (isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mpr h

/-- Composing `Φ` on the left with multiplication by a unitary element preserves and reflects
`PreservesStrongBJ`. -/
theorem preservesStrongBJ_unitary_mul_left_iff (u : unitary A) {Φ : A → A} :
    PreservesStrongBJ (fun a ↦ (u : A) * Φ a) ↔ PreservesStrongBJ Φ := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact (isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mp (h hab)
  · exact (isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mpr (h hab)

/-- Right multiplication by a unitary element preserves strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_mul_unitary_right (v : unitary A) :
    PreservesStrongBJ (fun a : A ↦ a * (v : A)) :=
  fun _ _ h ↦ (isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mpr h

/-- Composing `Φ` on the right with multiplication by a unitary element preserves and reflects
`PreservesStrongBJ`. -/
theorem preservesStrongBJ_mul_unitary_right_iff (v : unitary A) {Φ : A → A} :
    PreservesStrongBJ (fun a ↦ Φ a * (v : A)) ↔ PreservesStrongBJ Φ := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact (isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mp (h hab)
  · exact (isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mpr (h hab)

/-- Left multiplication by a unitary element preserves mutual strong Birkhoff--James
orthogonality. -/
theorem preservesMutualStrongBJ_unitary_mul_left (u : unitary A) :
    PreservesMutualStrongBJ (fun a : A ↦ (u : A) * a) :=
  (preservesStrongBJ_unitary_mul_left u).preservesMutualStrongBJ

/-- Composing `Φ` on the left with multiplication by a unitary element preserves and reflects
`PreservesMutualStrongBJ`. -/
theorem preservesMutualStrongBJ_unitary_mul_left_iff (u : unitary A) {Φ : A → A} :
    PreservesMutualStrongBJ (fun a ↦ (u : A) * Φ a) ↔ PreservesMutualStrongBJ Φ := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact ⟨(isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mp (h hab).1,
      (isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mp (h hab).2⟩
  · exact ⟨(isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mpr (h hab).1,
      (isStrongBirkhoffOrthogonal_unitary_mul_left_iff u).mpr (h hab).2⟩

/-- Right multiplication by a unitary element preserves mutual strong Birkhoff--James
orthogonality. -/
theorem preservesMutualStrongBJ_mul_unitary_right (v : unitary A) :
    PreservesMutualStrongBJ (fun a : A ↦ a * (v : A)) :=
  (preservesStrongBJ_mul_unitary_right v).preservesMutualStrongBJ

/-- Composing `Φ` on the right with multiplication by a unitary element preserves and reflects
`PreservesMutualStrongBJ`. -/
theorem preservesMutualStrongBJ_mul_unitary_right_iff (v : unitary A) {Φ : A → A} :
    PreservesMutualStrongBJ (fun a ↦ Φ a * (v : A)) ↔ PreservesMutualStrongBJ Φ := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact ⟨(isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mp (h hab).1,
      (isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mp (h hab).2⟩
  · exact ⟨(isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mpr (h hab).1,
      (isStrongBirkhoffOrthogonal_mul_unitary_right_iff v v).mpr (h hab).2⟩

end CStarInvariance

section StarAlgEquivInvariance

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A $*$-automorphism of a complex $C^*$-algebra preserves strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_starAlgEquiv (e : A ≃⋆ₐ[ℂ] A) :
    PreservesStrongBJ (e : A → A) :=
  fun _ _ h ↦ (isStrongBirkhoffOrthogonal_starAlgEquiv_iff e).mpr h

/-- A $*$-automorphism of a complex $C^*$-algebra preserves mutual strong Birkhoff--James
orthogonality. -/
theorem preservesMutualStrongBJ_starAlgEquiv (e : A ≃⋆ₐ[ℂ] A) :
    PreservesMutualStrongBJ (e : A → A) :=
  (preservesStrongBJ_starAlgEquiv e).preservesMutualStrongBJ

/-- Conjugating a self-map by a $*$-algebra equivalence between complex $C^*$-algebras preserves
and reflects `PreservesStrongBJ`. -/
theorem preservesStrongBJ_starAlgEquiv_conj_iff (e : A ≃⋆ₐ[ℂ] B) {Φ : B → B} :
    PreservesStrongBJ (e.symm ∘ Φ ∘ e) ↔ PreservesStrongBJ Φ :=
  preservesStrongBJ_ringEquiv_conj_iff e.toRingEquiv
    (NonUnitalStarAlgHom.isometry e e.injective)

/-- Conjugating a self-map by a $*$-algebra equivalence between complex $C^*$-algebras preserves
and reflects `PreservesMutualStrongBJ`. -/
theorem preservesMutualStrongBJ_starAlgEquiv_conj_iff (e : A ≃⋆ₐ[ℂ] B) {Φ : B → B} :
    PreservesMutualStrongBJ (e.symm ∘ Φ ∘ e) ↔ PreservesMutualStrongBJ Φ :=
  preservesMutualStrongBJ_ringEquiv_conj_iff e.toRingEquiv
    (NonUnitalStarAlgHom.isometry e e.injective)

end StarAlgEquivInvariance

end Preservers

/-! ### Minimal Two-Sided Ideals in Artin--Wedderburn Matrix Decompositions -/

section MinimalIdeals

/-- The `i`-th minimal two-sided ideal of the block matrix algebra
`∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ`, consisting of tuples vanishing away from
coordinate `i`. -/
def piMatrixMinimalIdeal {k : ℕ} {n : Fin k → ℕ} (i : Fin k) :
    TwoSidedIdeal (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :=
  TwoSidedIdeal.mk'
    {x | ∀ j ≠ i, x j = 0}
    (fun _ _ ↦ rfl)
    (fun hx hy j hj ↦ by simp [hx j hj, hy j hj])
    (fun hx j hj ↦ by simp [hx j hj])
    (fun {a x} hx j hj ↦ by simp [hx j hj])
    (fun {x b} hx j hj ↦ by simp [hx j hj])

/-- Definitional membership characterization for `piMatrixMinimalIdeal`. -/
theorem piMatrixMinimalIdeal_def {k : ℕ} {n : Fin k → ℕ} (i : Fin k)
    (x : ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    x ∈ piMatrixMinimalIdeal (n := n) i ↔ ∀ j ≠ i, x j = 0 := by
  simp [piMatrixMinimalIdeal]

@[simp, grind =]
theorem mem_piMatrixMinimalIdeal {k : ℕ} {n : Fin k → ℕ} (i : Fin k)
    (x : ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    x ∈ piMatrixMinimalIdeal (n := n) i ↔ ∀ j ≠ i, x j = 0 := by
  simp [piMatrixMinimalIdeal]

private lemma piSingle_one_mem_piMatrixMinimalIdeal {k : ℕ} {n : Fin k → ℕ} (i : Fin k) :
    (Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
      ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) ∈ piMatrixMinimalIdeal (n := n) i := by
  rw [mem_piMatrixMinimalIdeal]
  intro j hj
  exact Pi.single_eq_of_ne (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) ℂ) hj _

private lemma piSingle_one_ne_zero {k : ℕ} {n : Fin k → ℕ} (i : Fin k) [NeZero (n i)] :
    (Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
      ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  simp at h1

theorem piMatrixMinimalIdeal_ne_bot {k : ℕ} {n : Fin k → ℕ} (i : Fin k) [NeZero (n i)] :
    piMatrixMinimalIdeal (n := n) i ≠ ⊥ := by
  intro hbot
  have hmem : Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) ∈
      (⊥ : TwoSidedIdeal (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ)) :=
    hbot ▸ piSingle_one_mem_piMatrixMinimalIdeal i
  rw [TwoSidedIdeal.mem_bot] at hmem
  exact piSingle_one_ne_zero i hmem

theorem piMatrixMinimalIdeal_injective {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)] :
    Function.Injective (piMatrixMinimalIdeal (n := n)) := by
  intro i j hij
  by_contra hne
  have hmem : Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) ∈
      piMatrixMinimalIdeal (n := n) j :=
    hij ▸ piSingle_one_mem_piMatrixMinimalIdeal i
  have h0 := (mem_piMatrixMinimalIdeal j _).mp hmem i hne
  simp only [Pi.single_eq_same] at h0
  let r₀ : Fin (n i) := ⟨0, NeZero.pos (n i)⟩
  have h00 := congrFun (congrFun h0 r₀) r₀
  simp at h00

/-- Every `piMatrixMinimalIdeal (n := n) i` is an atom in the lattice of two-sided ideals when
`n i ≠ 0`. -/
theorem isAtom_piMatrixMinimalIdeal {k : ℕ} {n : Fin k → ℕ} (i : Fin k) [NeZero (n i)] :
    IsAtom (piMatrixMinimalIdeal (n := n) i) := by
  refine ⟨piMatrixMinimalIdeal_ne_bot i, fun J hJ_lt ↦ ?_⟩
  by_contra hJ_ne
  obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
    by_contra! hall
    apply hJ_ne
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [TwoSidedIdeal.mem_bot]
    exact hall y hy
  have hx_mem : x ∈ piMatrixMinimalIdeal (n := n) i := hJ_lt.le hxJ
  have hxi : x i ≠ 0 := by
    intro h0
    apply hx0
    ext j r s
    by_cases hji : j = i
    · subst hji; simp [h0]
    · simp [(mem_piMatrixMinimalIdeal i x).mp hx_mem j hji]
  let singleHom : Matrix (Fin (n i)) (Fin (n i)) ℂ →ₙ+*
      (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :=
    { toFun := fun M ↦ Pi.single i M
      map_zero' := Pi.single_zero i
      map_add' := fun M N ↦
        Pi.single_add (f := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) ℂ) i M N
      map_mul' := fun M N ↦ by
        ext j r s
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji] }
  let K : TwoSidedIdeal (Matrix (Fin (n i)) (Fin (n i)) ℂ) := J.comap singleHom
  have hxi_K : x i ∈ K := by
    rw [TwoSidedIdeal.mem_comap]
    have heq : singleHom (x i) = x := by
      ext j r s
      change (Pi.single i (x i) : ∀ l : Fin k, Matrix (Fin (n l)) (Fin (n l)) ℂ) j r s = x j r s
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, (mem_piMatrixMinimalIdeal i x).mp hx_mem j hji]
    rw [heq]
    exact hxJ
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot, TwoSidedIdeal.mem_bot] at hxi_K
    exact hxi hxi_K
  let _ : Nonempty (Fin (n i)) := ⟨⟨0, NeZero.pos (n i)⟩⟩
  have hK_top : K = ⊤ :=
    (TwoSidedIdeal.orderIsoMatrix.symm.isSimpleOrder.eq_bot_or_eq_top K).resolve_left hK_ne_bot
  have h1_mem : Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) ∈ J := by
    have h1K : (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) ∈ K := hK_top ▸ TwoSidedIdeal.mem_top _
    rwa [TwoSidedIdeal.mem_comap] at h1K
  have hle : piMatrixMinimalIdeal (n := n) i ≤ J := by
    intro y hy
    have hy_eq : Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) * y = y := by
      ext j r s
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, (mem_piMatrixMinimalIdeal i y).mp hy j hji]
    rw [← hy_eq]
    exact J.mul_mem_right _ y h1_mem
  exact hJ_lt.not_ge hle

/-- Every atom in the lattice of two-sided ideals of `∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ`
(with each `n j ≠ 0`) equals `piMatrixMinimalIdeal i` for a unique `i : Fin k`. -/
theorem existsUnique_eq_piMatrixMinimalIdeal_of_isAtom {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] {I : TwoSidedIdeal (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ)}
    (hI : IsAtom I) : ∃! i : Fin k, I = piMatrixMinimalIdeal (n := n) i := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! hall
    apply hI.ne_bot
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [TwoSidedIdeal.mem_bot]
    exact hall y hy
  obtain ⟨i, hxi⟩ : ∃ i : Fin k, x i ≠ 0 := by
    by_contra! hall
    exact hx0 (funext hall)
  let J := I ⊓ piMatrixMinimalIdeal (n := n) i
  have hsingle_mem : (Pi.single i (x i) :
      ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) ∈ J := by
    refine ⟨?_, (mem_piMatrixMinimalIdeal i _).mpr fun j hj ↦ by simp [hj]⟩
    have heq : (Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
        ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) * x = Pi.single i (x i) := by
      ext j r s
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [← heq]
    exact I.mul_mem_left _ x hxI
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    rw [hbot, TwoSidedIdeal.mem_bot] at hsingle_mem
    exact hxi (by simpa using congrFun hsingle_mem i)
  have hJI : J = I := (hI.le_iff_eq hJ_ne_bot).mp inf_le_left
  have hI_le : I ≤ piMatrixMinimalIdeal (n := n) i := hJI ▸ inf_le_right
  have hi : I = piMatrixMinimalIdeal (n := n) i :=
    ((isAtom_piMatrixMinimalIdeal i).le_iff_eq hI.ne_bot).mp hI_le
  exact ⟨i, hi, fun j hj ↦ piMatrixMinimalIdeal_injective (hj.symm.trans hi)⟩

/-- Canonical bijection between the minimal two-sided ideals (`IsAtom`) of a finite-dimensional
$C^*$-algebra `A` equipped with an Artin--Wedderburn isomorphism
`ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ` and the block index type `Fin k`. -/
noncomputable def minimalIdealEquivFin {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    {I : TwoSidedIdeal A // IsAtom I} ≃ Fin k where
  toFun I :=
    (existsUnique_eq_piMatrixMinimalIdeal_of_isAtom
      ((ψ.toRingEquiv.mapTwoSidedIdeal.isAtom_iff I.1).mpr I.2)).choose
  invFun i :=
    ⟨ψ.toRingEquiv.symm.mapTwoSidedIdeal (piMatrixMinimalIdeal (n := n) i),
      (ψ.toRingEquiv.symm.mapTwoSidedIdeal.isAtom_iff _).mpr (isAtom_piMatrixMinimalIdeal i)⟩
  left_inv I := by
    ext x
    have hspec :=
      (existsUnique_eq_piMatrixMinimalIdeal_of_isAtom
        ((ψ.toRingEquiv.mapTwoSidedIdeal.isAtom_iff I.1).mpr I.2)).choose_spec.1
    change x ∈ ψ.toRingEquiv.symm.mapTwoSidedIdeal
      (piMatrixMinimalIdeal (n := n) _) ↔ x ∈ I.1
    rw [← hspec, ← RingEquiv.mapTwoSidedIdeal_symm,
      ψ.toRingEquiv.mapTwoSidedIdeal.symm_apply_apply]
  right_inv i := by
    have hspec :=
      (existsUnique_eq_piMatrixMinimalIdeal_of_isAtom
        ((ψ.toRingEquiv.mapTwoSidedIdeal.isAtom_iff
          (ψ.toRingEquiv.symm.mapTwoSidedIdeal (piMatrixMinimalIdeal (n := n) i))).mpr
          ((ψ.toRingEquiv.symm.mapTwoSidedIdeal.isAtom_iff _).mpr
            (isAtom_piMatrixMinimalIdeal i)))).choose_spec.1
    have hcancel : ψ.toRingEquiv.mapTwoSidedIdeal
        (ψ.toRingEquiv.symm.mapTwoSidedIdeal (piMatrixMinimalIdeal (n := n) i)) =
        piMatrixMinimalIdeal (n := n) i := by
      rw [← RingEquiv.mapTwoSidedIdeal_symm, ψ.toRingEquiv.mapTwoSidedIdeal.apply_symm_apply]
    exact (piMatrixMinimalIdeal_injective (hcancel.symm.trans hspec)).symm

@[simp]
theorem minimalIdealEquivFin_symm_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) (i : Fin k) :
    ((minimalIdealEquivFin ψ).symm i : TwoSidedIdeal A) =
      ψ.toRingEquiv.symm.mapTwoSidedIdeal (piMatrixMinimalIdeal (n := n) i) :=
  rfl

/-- Applying `ψ.toRingEquiv.mapTwoSidedIdeal` to a minimal ideal `I` yields
`piMatrixMinimalIdeal (minimalIdealEquivFin ψ I)`. -/
theorem mapTwoSidedIdeal_minimalIdealEquivFin {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (I : {I : TwoSidedIdeal A // IsAtom I}) :
    ψ.toRingEquiv.mapTwoSidedIdeal I.1 =
      piMatrixMinimalIdeal (n := n) (minimalIdealEquivFin ψ I) :=
  (existsUnique_eq_piMatrixMinimalIdeal_of_isAtom
    ((ψ.toRingEquiv.mapTwoSidedIdeal.isAtom_iff I.1).mpr I.2)).choose_spec.1

/-- The complex vector space dimension of `piMatrixMinimalIdeal (n := n) i` is `(n i) ^ 2`. -/
theorem finrank_piMatrixMinimalIdeal {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    Module.finrank ℂ ((piMatrixMinimalIdeal (n := n) i).asIdeal.restrictScalars ℂ) =
      n i ^ 2 := by
  let f : Matrix (Fin (n i)) (Fin (n i)) ℂ →ₗ[ℂ]
      ((piMatrixMinimalIdeal (n := n) i).asIdeal.restrictScalars ℂ) :=
    { toFun := fun M ↦ ⟨Pi.single i M, by
        change (Pi.single i M : ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) ∈
          piMatrixMinimalIdeal (n := n) i
        rw [mem_piMatrixMinimalIdeal]
        intro j hj
        exact Pi.single_eq_of_ne (M := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) ℂ) hj M⟩
      map_add' := fun M N ↦
        Subtype.ext (Pi.single_add (f := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) ℂ) i M N)
      map_smul' := fun c M ↦
        Subtype.ext (Pi.single_smul (f := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) ℂ) i c M) }
  let g : ((piMatrixMinimalIdeal (n := n) i).asIdeal.restrictScalars ℂ) →ₗ[ℂ]
      Matrix (Fin (n i)) (Fin (n i)) ℂ :=
    { toFun := fun x ↦ x.1 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : Matrix (Fin (n i)) (Fin (n i)) ℂ ≃ₗ[ℂ]
      ((piMatrixMinimalIdeal (n := n) i).asIdeal.restrictScalars ℂ) :=
    LinearEquiv.ofLinearMap f g
      (LinearMap.ext fun x ↦ Subtype.ext <| by
        ext j r s
        by_cases hji : j = i
        · subst hji; simp [f, g]
        · have hx : x.1 ∈ piMatrixMinimalIdeal (n := n) i := x.2
          simp [f, g, hji, (mem_piMatrixMinimalIdeal i x.1).mp hx j hji])
      (LinearMap.ext fun M ↦ by simp [f, g])
  rw [← e.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

/-- Under a $*$-isomorphism `ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ`, the
complex dimension of the minimal ideal corresponding to `i : Fin k` is `(n i) ^ 2`. -/
theorem finrank_minimalIdealEquivFin_symm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) (i : Fin k) :
    Module.finrank ℂ
        (((minimalIdealEquivFin ψ).symm i : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
      n i ^ 2 := by
  let e : (((minimalIdealEquivFin ψ).symm i : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) ≃ₗ[ℂ]
      ((piMatrixMinimalIdeal (n := n) i).asIdeal.restrictScalars ℂ) :=
    { toFun := fun x ↦ ⟨ψ x.1, by
        have hx := x.2
        change x.1 ∈ ψ.toRingEquiv.symm.mapTwoSidedIdeal (piMatrixMinimalIdeal (n := n) i) at hx
        rw [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap] at hx
        exact hx⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, by
        change ψ.symm y.1 ∈
          ψ.toRingEquiv.symm.mapTwoSidedIdeal (piMatrixMinimalIdeal (n := n) i)
        rw [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
        change ψ (ψ.symm y.1) ∈ piMatrixMinimalIdeal (n := n) i
        rw [ψ.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add ψ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul ψ c x.1) }
  rw [e.finrank_eq, finrank_piMatrixMinimalIdeal]

/-- A permutation `π` of `Fin k` respects matrix block sizes `n (π i) = n i` if and only if
it preserves the complex dimensions of the corresponding minimal two-sided ideals of `A`. -/
theorem finrank_minimalIdeal_eq_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (π : Equiv.Perm (Fin k)) (i : Fin k) :
    n (π i) = n i ↔
      Module.finrank ℂ
          (((minimalIdealEquivFin ψ).symm (π i) : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
        Module.finrank ℂ
          (((minimalIdealEquivFin ψ).symm i : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) := by
  rw [finrank_minimalIdealEquivFin_symm, finrank_minimalIdealEquivFin_symm]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.pow_left_injective two_ne_zero h⟩

end MinimalIdeals

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

/-! ### Conjugate-Linear Basis Involution $J$ -/

section ConjBasisInvolution

private lemma conjBasisInvolution_inner {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (x : H) (j : ι) :
    ⟪b j, ∑ i : ι, star ⟪b i, x⟫_ℂ • b i⟫_ℂ = star ⟪b j, x⟫_ℂ := by
  classical
  rw [inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]

/-- Given an orthonormal basis `b` of a finite-dimensional complex inner product space `H`,
`conjBasisInvolution b : H ≃ₗᵢ⋆[ℂ] H` is the conjugate-linear isometric involution
$x \mapsto \sum_i \overline{\langle b_i, x \rangle} b_i$. -/
noncomputable def conjBasisInvolution {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) : H ≃ₗᵢ⋆[ℂ] H where
  toFun x := ∑ i : ι, star ⟪b i, x⟫_ℂ • b i
  invFun x := ∑ i : ι, star ⟪b i, x⟫_ℂ • b i
  left_inv x := by
    simp only [conjBasisInvolution_inner b x, star_star]
    exact b.sum_repr' x
  right_inv x := by
    simp only [conjBasisInvolution_inner b x, star_star]
    exact b.sum_repr' x
  map_add' x y := by
    simp_rw [inner_add_right, star_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp_rw [inner_smul_right, star_mul, mul_comm _ (star c), mul_smul, ← Finset.smul_sum]
    simp only [starRingEnd_apply]
  norm_map' x := by
    have hsq : ‖∑ i : ι, star ⟪b i, x⟫_ℂ • b i‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (∑ i : ι, star ⟪b i, x⟫_ℂ • b i),
        ← b.sum_sq_norm_inner_right x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conjBasisInvolution_inner b x j, norm_star]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional expansion of `conjBasisInvolution`. -/
theorem conjBasisInvolution_def {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (x : H) :
    conjBasisInvolution b x = ∑ i : ι, star ⟪b i, x⟫_ℂ • b i :=
  rfl

theorem conjBasisInvolution_apply {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (x : H) :
    conjBasisInvolution b x = ∑ i : ι, star ⟪b i, x⟫_ℂ • b i :=
  rfl

@[simp]
theorem conjBasisInvolution_symm {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) :
    (conjBasisInvolution b).symm = conjBasisInvolution b :=
  rfl

@[simp]
theorem conjBasisInvolution_conjBasisInvolution {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (x : H) :
    conjBasisInvolution b (conjBasisInvolution b x) = x :=
  (conjBasisInvolution b).left_inv x

@[simp]
theorem conjBasisInvolution_basisFun_apply {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    (conjBasisInvolution (EuclideanSpace.basisFun n ℂ) x).ofLp = star x.ofLp := by
  classical
  ext i
  rw [conjBasisInvolution_apply]
  simp_rw [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.basisFun_inner,
    EuclideanSpace.basisFun_apply]
  simp [Pi.single_apply]

/-- For the standard orthonormal basis of $\mathbb{C}^n$, conjugating a matrix operator by
`conjBasisInvolution` produces entrywise complex conjugation: $J X J = \overline{X}$. -/
theorem conjBasisInvolution_toEuclideanLin_conjBasisInvolution {n : Type*} [Fintype n]
    [DecidableEq n] (X : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    conjBasisInvolution (EuclideanSpace.basisFun n ℂ)
        (toEuclideanLin X (conjBasisInvolution (EuclideanSpace.basisFun n ℂ) x)) =
      toEuclideanLin (X.map (starRingEnd ℂ)) x := by
  apply WithLp.ofLp_injective
  ext i
  rw [conjBasisInvolution_basisFun_apply]
  change star ((toEuclideanCLM (n := n) (𝕜 := ℂ) X
      (conjBasisInvolution (EuclideanSpace.basisFun n ℂ) x)).ofLp i) =
    (toEuclideanCLM (n := n) (𝕜 := ℂ) (X.map (starRingEnd ℂ)) x).ofLp i
  rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, conjBasisInvolution_basisFun_apply]
  simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul, star_star, map_apply,
    starRingEnd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end ConjBasisInvolution

/-! ### Stampfli--Magajna--Bhatia--Šemrl Theorem on $M_n(\mathbb{C})$ -/

section Stampfli

/-- **Stampfli--Magajna--Bhatia--Šemrl theorem**: for `A, B : Matrix n n ℂ` (`[Nonempty n]`)
with the $\ell^2$-operator norm, `CStarAlgebra.IsStrongBirkhoffOrthogonal A B` holds if and only
if there exists a unit vector `x : EuclideanSpace ℂ n` attaining `‖toEuclideanLin A x‖ = ‖A‖`
and satisfying `Bᴴ *ᵥ (A *ᵥ x.ofLp) = 0`. -/
theorem isStrongBirkhoffOrthogonal_iff_exists_unit_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A B : Matrix n n ℂ) :
    CStarAlgebra.IsStrongBirkhoffOrthogonal A B ↔
      ∃ x : EuclideanSpace ℂ n,
        ‖x‖ = 1 ∧ ‖toEuclideanLin A x‖ = ‖A‖ ∧ Bᴴ *ᵥ (A *ᵥ x.ofLp) = 0 :=
  isStrongBirkhoffOrthogonal_iff_exists_unit_norm_eq_and_conjTranspose_mulVec_eq_zero

end Stampfli

/-! ### Rank-One Outer Product `ketBra` ($x \otimes y$) -/

section KetBra

/-- Rank-one outer product matrix `ketBra x y = vecMulVec x (star y)` ($x \otimes y$), acting on
vectors by `(ketBra x y) *ᵥ z = (star y ⬝ᵥ z) • x`. -/
def ketBra {n : Type*} (x y : n → ℂ) : Matrix n n ℂ :=
  vecMulVec x (star y)

/-- Definitional unfolding of `ketBra`. -/
theorem ketBra_def {n : Type*} (x y : n → ℂ) :
    ketBra x y = vecMulVec x (star y) :=
  rfl

@[simp, grind =]
theorem ketBra_apply {n : Type*} (x y : n → ℂ) (i j : n) :
    ketBra x y i j = x i * star (y j) :=
  rfl

@[simp]
theorem ketBra_zero_left {n : Type*} (y : n → ℂ) :
    ketBra (0 : n → ℂ) y = 0 := by
  ext i j; simp

@[simp]
theorem ketBra_zero_right {n : Type*} (x : n → ℂ) :
    ketBra x (0 : n → ℂ) = 0 := by
  ext i j; simp

theorem ketBra_add_left {n : Type*} (x₁ x₂ y : n → ℂ) :
    ketBra (x₁ + x₂) y = ketBra x₁ y + ketBra x₂ y := by
  ext i j; simp [add_mul]

theorem ketBra_add_right {n : Type*} (x y₁ y₂ : n → ℂ) :
    ketBra x (y₁ + y₂) = ketBra x y₁ + ketBra x y₂ := by
  ext i j; simp [mul_add]

theorem ketBra_sub_left {n : Type*} (x₁ x₂ y : n → ℂ) :
    ketBra (x₁ - x₂) y = ketBra x₁ y - ketBra x₂ y := by
  ext i j; simp [sub_mul]

theorem ketBra_sub_right {n : Type*} (x y₁ y₂ : n → ℂ) :
    ketBra x (y₁ - y₂) = ketBra x y₁ - ketBra x y₂ := by
  ext i j; simp [mul_sub]

@[simp]
theorem ketBra_neg_left {n : Type*} (x y : n → ℂ) :
    ketBra (-x) y = -ketBra x y := by
  ext i j; simp

@[simp]
theorem ketBra_neg_right {n : Type*} (x y : n → ℂ) :
    ketBra x (-y) = -ketBra x y := by
  ext i j; simp

@[simp]
theorem ketBra_smul_left {n : Type*} (c : ℂ) (x y : n → ℂ) :
    ketBra (c • x) y = c • ketBra x y := by
  ext i j; simp [mul_assoc]

@[simp]
theorem ketBra_smul_right {n : Type*} (c : ℂ) (x y : n → ℂ) :
    ketBra x (c • y) = star c • ketBra x y := by
  ext i j; simp [mul_left_comm]

@[simp]
theorem ketBra_conjTranspose {n : Type*} (x y : n → ℂ) :
    (ketBra x y)ᴴ = ketBra y x := by
  ext i j; simp [mul_comm]

theorem ketBra_transpose {n : Type*} (x y : n → ℂ) :
    (ketBra x y)ᵀ = vecMulVec (star y) x := by
  ext i j; simp [vecMulVec_apply, mul_comm]

theorem ketBra_transpose_of_star_eq {n : Type*} {x y : n → ℂ} (hx : star x = x)
    (hy : star y = y) : (ketBra x y)ᵀ = ketBra y x := by
  ext i j
  have hxi : star (x j) = x j := congrFun hx j
  have hyi : star (y i) = y i := congrFun hy i
  simp only [transpose_apply, ketBra_apply, hxi, hyi, mul_comm]

theorem mul_ketBra {n : Type*} [Fintype n] (P : Matrix n n ℂ) (x y : n → ℂ) :
    P * ketBra x y = ketBra (P *ᵥ x) y := by
  ext i j
  simp [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem ketBra_mul {n : Type*} [Fintype n] (x y : n → ℂ) (Q : Matrix n n ℂ) :
    ketBra x y * Q = ketBra x (Qᴴ *ᵥ y) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, mulVec, conjTranspose_apply, dotProduct,
    star_sum, star_mul, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
theorem ketBra_mul_ketBra {n : Type*} [Fintype n] (x₁ y₁ x₂ y₂ : n → ℂ) :
    ketBra x₁ y₁ * ketBra x₂ y₂ = (star y₁ ⬝ᵥ x₂) • ketBra x₁ y₂ := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply]
  ring

@[simp]
theorem ketBra_mulVec {n : Type*} [Fintype n] (x y z : n → ℂ) :
    ketBra x y *ᵥ z = (star y ⬝ᵥ z) • x := by
  ext i
  simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]

theorem rank_ketBra_le_one {n : Type*} [Fintype n] (x y : n → ℂ) :
    (ketBra x y).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le x (star y)

@[simp]
theorem ketBra_eq_zero_iff {n : Type*} (x y : n → ℂ) :
    ketBra x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x = 0
    · exact Or.inl hx
    · right
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra! hall
        exact hx (funext hall)
      ext j
      have hij : ketBra x y i j = 0 := by
        rw [h]
        rfl
      rw [ketBra_apply, mul_eq_zero] at hij
      exact star_eq_zero.mp (hij.resolve_left hi)
  · rcases h with rfl | rfl <;> simp

theorem rank_ketBra_eq_one {n : Type*} [Fintype n] {x y : n → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (ketBra x y).rank = 1 := by
  refine le_antisymm (rank_ketBra_le_one x y) ?_
  classical
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! hall
    exact hy (funext hall)
  have hne : ketBra x y *ᵥ Pi.single j 1 ≠ 0 := by
    have hmul : ketBra x y *ᵥ Pi.single j 1 = star (y j) • x := by
      rw [ketBra_mulVec, dotProduct_single, mul_one]
      rfl
    rw [hmul]
    exact smul_ne_zero (star_ne_zero.mpr hj) hx
  have hrange : LinearMap.range (ketBra x y).mulVecLin ≠ ⊥ := by
    intro hbot
    apply hne
    have hmem : ketBra x y *ᵥ Pi.single j 1 ∈ LinearMap.range (ketBra x y).mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  by_contra hlt
  have h0 : (ketBra x y).rank = 0 := by omega
  exact hrange (Submodule.finrank_eq_zero.mp h0)

@[simp]
theorem l2_opNorm_ketBra {n : Type*} [Fintype n] [DecidableEq n] (x y : EuclideanSpace ℂ n) :
    ‖ketBra x.ofLp y.ofLp‖ = ‖x‖ * ‖y‖ := by
  have hclm : toEuclideanCLM (n := n) (𝕜 := ℂ) (ketBra x.ofLp y.ofLp) =
      InnerProductSpace.rankOne ℂ x y := by
    ext1 v
    change toEuclideanLin (ketBra x.ofLp y.ofLp) v = InnerProductSpace.rankOne ℂ x y v
    have hsymm : toEuclideanLin.symm (InnerProductSpace.rankOne ℂ x y).toLinearMap =
        ketBra x.ofLp y.ofLp :=
      InnerProductSpace.symm_toEuclideanLin_rankOne x y
    rw [← hsymm, LinearEquiv.apply_symm_apply]
    rfl
  rw [← l2_opNorm_toEuclideanCLM, hclm, InnerProductSpace.norm_rankOne]

end KetBra

/-! ### Block-Diagonal Invertibility, Block Rank, Permutations, and Conjugations -/

section BlockHelpers

/-- An element of a finite product of square matrix rings is a unit if and only if every block
is a unit. -/
theorem isUnit_pi_matrix_iff {ι : Type*} {m : ι → ℕ} {R : Type*} [CommRing R]
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) R} :
    IsUnit A ↔ ∀ i, IsUnit (A i) :=
  Pi.isUnit_iff

/-- An element of a finite product of square matrix algebras over a field is singular if and only
if at least one block has zero determinant. -/
theorem not_isUnit_pi_matrix_iff_exists_det_eq_zero {ι : Type*} {m : ι → ℕ}
    {F : Type*} [Field F] {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F} :
    ¬ IsUnit A ↔ ∃ i, (A i).det = 0 := by
  rw [isUnit_pi_matrix_iff]
  simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  push Not
  rfl

/-- Total rank of a block-diagonal matrix tuple `A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R`,
defined as the sum `∑ i : Fin k, (A i).rank`. -/
noncomputable def blockRank {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) : ℕ :=
  ∑ i : Fin k, (A i).rank

/-- Definitional unfolding of `blockRank`. -/
theorem blockRank_def {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    blockRank A = ∑ i : Fin k, (A i).rank :=
  rfl

@[simp]
theorem blockRank_zero {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R] [Nontrivial R] :
    blockRank (0 : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) = 0 := by
  simp [blockRank]

@[simp]
theorem blockRank_piSingle {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) R) :
    blockRank (Pi.single i M) = M.rank := by
  classical
  simp only [blockRank]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem blockRank_add_le {k : ℕ} {n : Fin k → ℕ} {F : Type*} [Field F]
    (A B : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F) :
    blockRank (A + B) ≤ blockRank A + blockRank B := by
  simp only [blockRank, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrange : LinearMap.range (A i + B i).mulVecLin ≤
      LinearMap.range (A i).mulVecLin ⊔ LinearMap.range (B i).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right ⟨v, rfl⟩)
  exact (Submodule.finrank_mono hrange).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A block-diagonal matrix tuple over a field is invertible if and only if its `blockRank` equals
the sum of its block sizes `∑ i : Fin k, n i`. -/
theorem isUnit_pi_matrix_iff_blockRank_eq_sum {k : ℕ} {n : Fin k → ℕ} {F : Type*} [Field F]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F) :
    IsUnit A ↔ blockRank A = ∑ i : Fin k, n i := by
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), (A i).rank ≤ n i := fun i _ ↦
    (A i).rank_le_width
  have hblock : ∀ i : Fin k, IsUnit (A i) ↔ (A i).rank = n i := fun i ↦ by
    rw [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
      Fintype.card_fin]
  rw [isUnit_pi_matrix_iff, blockRank]
  refine ⟨fun h ↦ Finset.sum_congr rfl fun i _ ↦ (hblock i).mp (h i), fun hsum i ↦ ?_⟩
  exact (hblock i).mpr ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i))

private lemma reindex_finCongr_eq_of_eq {k : ℕ} {n : Fin k → ℕ} {R : Type*}
    {i j l : Fin k} (hij : j = i) (h1 : n j = n l) (h2 : n l = n i)
    (A : ∀ m, Matrix (Fin (n m)) (Fin (n m)) R) :
    ((A j).reindex (finCongr h1) (finCongr h1)).reindex (finCongr h2) (finCongr h2) = A i := by
  subst hij
  ext r s
  simp [Matrix.reindex_apply]

/-- Ring automorphism of `∀ i, Matrix (Fin (n i)) (Fin (n i)) R` induced by a block-size-preserving
permutation `π` of `Fin k`. -/
def blockPermRingEquiv {k : ℕ} {n : Fin k → ℕ} (R : Type*) [Semiring R]
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) :
    (∀ i, Matrix (Fin (n i)) (Fin (n i)) R) ≃+*
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) R) where
  toFun A i := (A (π i)).reindex (finCongr (hπ i)) (finCongr (hπ i))
  invFun B j := (B (π.symm j)).reindex
    (finCongr ((hπ (π.symm j)).symm.trans (congrArg n (π.apply_symm_apply j))))
    (finCongr ((hπ (π.symm j)).symm.trans (congrArg n (π.apply_symm_apply j))))
  left_inv A := by
    funext i
    exact reindex_finCongr_eq_of_eq (π.apply_symm_apply i)
      (hπ (π.symm i)) ((hπ (π.symm i)).symm.trans (congrArg n (π.apply_symm_apply i))) A
  right_inv B := by
    funext i
    exact reindex_finCongr_eq_of_eq (π.symm_apply_apply i)
      ((hπ (π.symm (π i))).symm.trans (congrArg n (π.apply_symm_apply (π i))))
      (hπ i) B
  map_mul' A B := by
    funext i
    exact (Matrix.reindexRingEquiv R (finCongr (hπ i))).map_mul (A (π i)) (B (π i))
  map_add' A B := by
    funext i
    exact (Matrix.reindexRingEquiv R (finCongr (hπ i))).map_add (A (π i)) (B (π i))

/-- Definitional unfolding of `blockPermRingEquiv`. -/
theorem blockPermRingEquiv_def {k : ℕ} {n : Fin k → ℕ} (R : Type*) [Semiring R]
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (i : Fin k) :
    blockPermRingEquiv R π hπ A i =
      (A (π i)).reindex (finCongr (hπ i)) (finCongr (hπ i)) :=
  rfl

@[simp, grind =]
theorem blockPermRingEquiv_apply {k : ℕ} {n : Fin k → ℕ} (R : Type*) [Semiring R]
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (i : Fin k) :
    blockPermRingEquiv R π hπ A i =
      (A (π i)).reindex (finCongr (hπ i)) (finCongr (hπ i)) :=
  rfl

@[simp]
theorem blockPermRingEquiv_refl {k : ℕ} {n : Fin k → ℕ} (R : Type*) [Semiring R] :
    blockPermRingEquiv (n := n) R (Equiv.refl (Fin k)) (fun _ ↦ rfl) = RingEquiv.refl _ := by
  ext A i r s
  rfl

theorem blockPermRingEquiv_symm {k : ℕ} {n : Fin k → ℕ} (R : Type*) [Semiring R]
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) :
    (blockPermRingEquiv R π hπ).symm =
      blockPermRingEquiv R π.symm
        (fun i ↦ (hπ (π.symm i)).symm.trans (congrArg n (π.apply_symm_apply i))) :=
  rfl

/-- $*$-algebra automorphism of `∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ` induced by a
block-size-preserving permutation `π` of `Fin k`. -/
def blockPermStarAlgEquiv {k : ℕ} {n : Fin k → ℕ} (π : Equiv.Perm (Fin k))
    (hπ : ∀ i : Fin k, n (π i) = n i) :
    (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) where
  __ := blockPermRingEquiv ℂ π hπ
  map_smul' c A := by
    funext i
    ext r s
    simp [blockPermRingEquiv_apply, Matrix.reindex_apply]
  map_star' A := by
    funext i
    change ((A (π i)).reindex (finCongr (hπ i)) (finCongr (hπ i)))ᴴ =
      ((A (π i))ᴴ).reindex (finCongr (hπ i)) (finCongr (hπ i))
    exact Matrix.conjTranspose_reindex (finCongr (hπ i)) (finCongr (hπ i)) (A (π i))

/-- Definitional unfolding of `blockPermStarAlgEquiv`. -/
theorem blockPermStarAlgEquiv_def {k : ℕ} {n : Fin k → ℕ} (π : Equiv.Perm (Fin k))
    (hπ : ∀ i : Fin k, n (π i) = n i) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) (i : Fin k) :
    blockPermStarAlgEquiv π hπ A i =
      (A (π i)).reindex (finCongr (hπ i)) (finCongr (hπ i)) :=
  rfl

@[simp, grind =]
theorem blockPermStarAlgEquiv_apply {k : ℕ} {n : Fin k → ℕ} (π : Equiv.Perm (Fin k))
    (hπ : ∀ i : Fin k, n (π i) = n i) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) (i : Fin k) :
    blockPermStarAlgEquiv π hπ A i =
      (A (π i)).reindex (finCongr (hπ i)) (finCongr (hπ i)) :=
  rfl

@[simp]
theorem blockPermStarAlgEquiv_refl {k : ℕ} {n : Fin k → ℕ} :
    blockPermStarAlgEquiv (n := n) (Equiv.refl (Fin k)) (fun _ ↦ rfl) = StarAlgEquiv.refl ℂ _ := by
  ext A i r s
  rfl

theorem blockPermStarAlgEquiv_symm {k : ℕ} {n : Fin k → ℕ} (π : Equiv.Perm (Fin k))
    (hπ : ∀ i : Fin k, n (π i) = n i) :
    (blockPermStarAlgEquiv π hπ).symm =
      blockPermStarAlgEquiv π.symm
        (fun i ↦ (hπ (π.symm i)).symm.trans (congrArg n (π.apply_symm_apply i))) :=
  rfl

theorem toRingEquiv_blockPermStarAlgEquiv {k : ℕ} {n : Fin k → ℕ} (π : Equiv.Perm (Fin k))
    (hπ : ∀ i : Fin k, n (π i) = n i) :
    (blockPermStarAlgEquiv π hπ).toRingEquiv = blockPermRingEquiv ℂ π hπ :=
  rfl

/-- Given a subset `J : Set (Fin k)` of blocks, `blockDagger J` is the ring automorphism of
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` acting as the identity on blocks `i ∈ J` and
entrywise complex conjugation on blocks `i ∉ J`. -/
noncomputable def blockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) :
    (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃+*
      (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
  classical
  exact
    { toFun := fun A i ↦ if i ∈ J then A i else (A i).map (starRingEnd ℂ)
      invFun := fun A i ↦ if i ∈ J then A i else (A i).map (starRingEnd ℂ)
      left_inv := fun A ↦ by
        funext i
        by_cases hi : i ∈ J
        · simp [hi]
        · simp [hi, Matrix.map_map, Function.comp_def]
      right_inv := fun A ↦ by
        funext i
        by_cases hi : i ∈ J
        · simp [hi]
        · simp [hi, Matrix.map_map, Function.comp_def]
      map_mul' := fun A B ↦ by
        funext i
        by_cases hi : i ∈ J
        · simp [hi]
        · simp only [Pi.mul_apply, hi, ↓reduceIte]
          ext r s
          simp [Matrix.mul_apply]
      map_add' := fun A B ↦ by
        funext i
        by_cases hi : i ∈ J
        · simp [hi]
        · simp only [Pi.add_apply, hi, ↓reduceIte]
          ext r s
          simp }

@[simp]
theorem blockDagger_apply_of_mem {k : ℕ} {n : Fin k → ℕ} {J : Set (Fin k)}
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) {i : Fin k} (hi : i ∈ J) :
    blockDagger J A i = A i := by
  classical
  change (if i ∈ J then A i else (A i).map (starRingEnd ℂ)) = A i
  simp [hi]

@[simp]
theorem blockDagger_apply_of_notMem {k : ℕ} {n : Fin k → ℕ} {J : Set (Fin k)}
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) {i : Fin k} (hi : i ∉ J) :
    blockDagger J A i = (A i).map (starRingEnd ℂ) := by
  classical
  change (if i ∈ J then A i else (A i).map (starRingEnd ℂ)) = (A i).map (starRingEnd ℂ)
  simp [hi]

/-- Definitional characterization of `blockDagger`. -/
theorem blockDagger_def {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) [DecidablePred (· ∈ J)]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) (i : Fin k) :
    blockDagger J A i = if i ∈ J then A i else (A i).map (starRingEnd ℂ) := by
  by_cases hi : i ∈ J
  · simp [hi]
  · simp [hi]

@[simp]
theorem blockDagger_symm {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) :
    (blockDagger (n := n) J).symm = blockDagger (n := n) J :=
  rfl

@[simp]
theorem blockDagger_blockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k))
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    blockDagger J (blockDagger J A) = A :=
  (blockDagger J).left_inv A

@[simp]
theorem blockDagger_real_smul {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) (r : ℝ)
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    blockDagger J (r • A) = r • blockDagger J A := by
  funext i
  by_cases hi : i ∈ J
  · simp [hi]
  · simp only [Pi.smul_apply, blockDagger_apply_of_notMem _ hi]
    ext a b
    simp [Complex.real_smul]

@[simp]
theorem blockDagger_star {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k))
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    blockDagger J (star A) = star (blockDagger J A) := by
  funext i
  by_cases hi : i ∈ J
  · simp [hi]
  · simp only [Pi.star_apply, blockDagger_apply_of_notMem _ hi]
    ext a b
    simp [Matrix.star_eq_conjTranspose]

/-- Coordinatewise block conjugation `blockDagger J` is an isometry for the $\ell^\infty$ operator
norm on `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ`. -/
theorem isometry_blockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) :
    Isometry (blockDagger (n := n) J) := by
  refine AddMonoidHomClass.isometry_of_norm (blockDagger J) fun A ↦ ?_
  have hcoord : ∀ i : Fin k, ‖blockDagger J A i‖ = ‖A i‖ := fun i ↦ by
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, l2_opNorm_map_star]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦ ?_
    exact (hcoord i).le.trans (norm_le_pi_norm A i)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (blockDagger J A))).mpr fun i ↦ ?_
    exact (hcoord i).symm.le.trans (norm_le_pi_norm (blockDagger J A) i)

/-- Every map of the standard form
`fun a ↦ γ • ((u : _) * blockDagger J (blockPermStarAlgEquiv π hπ a) * (v : _))` with `γ > 0`,
unitaries `u, v`, block-size-preserving permutation `π`, and conjugation set `J` is an additive
surjection that preserves both strong and mutual strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul {k : ℕ} {n : Fin k → ℕ}
    {γ : ℝ} (hγ : 0 < γ)
    (u v : unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ))
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) (J : Set (Fin k)) :
    let Φ : (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) →
        (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
      fun a ↦ γ • ((u : _) * blockDagger J (blockPermStarAlgEquiv π hπ a) * (v : _))
    (∀ a b, Φ (a + b) = Φ a + Φ b) ∧
      Function.Surjective Φ ∧
      PreservesStrongBJ Φ ∧
      PreservesMutualStrongBJ Φ := by
  intro Φ
  have hadd : ∀ a b, Φ (a + b) = Φ a + Φ b := by
    intro a b
    dsimp [Φ]
    rw [map_add, map_add, mul_add, add_mul, smul_add]
  have hsurj : Function.Surjective Φ := by
    intro y
    let B := ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ
    refine ⟨(blockPermStarAlgEquiv π hπ).symm
      (blockDagger J (γ⁻¹ • (star (u : B) * y * star (v : B)))), ?_⟩
    dsimp [Φ]
    rw [StarAlgEquiv.apply_symm_apply, blockDagger_blockDagger, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    have hu : (u : B) * star (u : B) = 1 := Unitary.mul_star_self_of_mem u.2
    have hv : star (v : B) * (v : B) = 1 := Unitary.star_mul_self_of_mem v.2
    calc
      (u : B) * (star (u : B) * y * star (v : B)) * (v : B) =
          ((u : B) * star (u : B)) * y * (star (v : B) * (v : B)) := by simp only [mul_assoc]
      _ = y := by rw [hu, hv, one_mul, mul_one]
  have hstrong : PreservesStrongBJ Φ := by
    let B := ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ
    let f₁ : B → B := fun x ↦ γ • x
    let f₂ : B → B := fun x ↦ (u : B) * x
    let f₃ : B → B := fun x ↦ x * (v : B)
    have hcomp : Φ =
        f₁ ∘ (f₂ ∘ (f₃ ∘ (⇑(blockDagger (n := n) J) ∘ ⇑(blockPermStarAlgEquiv π hπ)))) := by
      funext a
      dsimp [Φ, f₁, f₂, f₃]
      rw [mul_assoc]
    rw [hcomp]
    refine (preservesStrongBJ_smul_pos hγ).comp ?_
    refine (preservesStrongBJ_unitary_mul_left u).comp ?_
    refine (preservesStrongBJ_mul_unitary_right v).comp ?_
    refine (preservesStrongBJ_ringEquiv
      (blockDagger J) (isometry_blockDagger J)).comp ?_
    exact preservesStrongBJ_starAlgEquiv (blockPermStarAlgEquiv π hπ)
  exact ⟨hadd, hsurj, hstrong, hstrong.preservesMutualStrongBJ⟩

end BlockHelpers

end Papers.arxiv_2605_08096
