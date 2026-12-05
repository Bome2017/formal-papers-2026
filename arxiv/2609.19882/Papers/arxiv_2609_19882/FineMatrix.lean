module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_19882.Defs

import PaperLib.LinearAlgebra.Projective.Nakayama
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Fine, $t$-Fine, and Generalized $t$-Fine Matrix Rings

Matrix Jacobson radical structure, elementary transvection conjugations, triangular block
decompositions, generalized $t$-fine matrix rings over algebras over fields with at least three
elements, and unconditional matrix-ring preservation for fine rings (Călugăreanu–Lam) and $t$-fine
rings (Bien–Danchev–Ramezan-Nassab) from Mai Hoang Bien, Peter Vassilev Danchev, and Mojtaba
Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings* (`arXiv:2609.19882`), proved in
standard Lean axioms.

## Main declarations

* `mem_jacobson_matrix_iff`, `matrixQuotientJacobsonRingEquiv`,
  `matrixQuotientJacobsonRingEquiv_mk`: entrywise characterization of
  $\mathrm{J}(\mathbb{M}_n(R)) = \mathbb{M}_n(\mathrm{J}(R))$ and canonical ring isomorphism
  $\mathbb{M}_n(R) / \mathrm{J}(\mathbb{M}_n(R)) \simeq \mathbb{M}_n(R / \mathrm{J}(R))$.
* `transvectionUnit`, `transvectionUnit_val`, `transvectionUnit_inv_val`,
  `notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub`: elementary transvection units
  $T_{ij}(\alpha) = I_n + \alpha E_{ij}$ and Jacobson-avoidance under invertible scalar differences.
* `isNilpotent_fromBlocks_upper`, `isUnit_fromBlocks_lower`, `isOfFinOrder_fromBlocks_lower`,
  `isFineElement_fromBlocks`, `isTFineElement_fromBlocks`: block-triangular nilpotent/torsion-unit
  decomposition engine for $2 \times 2$ block matrices.
* `isGeneralizedTFineRing_matrix_of_algebra`: if $F$ is a field with $|F| \ge 3$ and $R$ is a
  generalized $t$-fine $F$-algebra, then $\mathbb{M}_n(R)$ is generalized $t$-fine for every
  $n > 0$.
* `isTFineRing_matrix_two_zmod_two`, `IsFineRing.matrix`, `DivisionRing.isFineRing_matrix`,
  `Field.isFineRing_matrix`, `IsTFineRing.matrix`, `IsLocallyFiniteField.isTFineRing_matrix`:
  unconditional preservation of `IsFineRing` and `IsTFineRing` under $\mathbb{M}_n(-)$ ($n > 0$).

## Source correspondence
In `Generalized_t-Fine_Rings__final.tex`: Subsection 2.3
(`Matrix Rings`, lines 462–464 and 505–692), covering elementary transvections $T_{ij}(\alpha)$
(lines 505–508), Remark 2.18 (`\label{r1}`, lines 512–524; part (1) is `IsTFineElement.conj` in
`Defs.lean`, part (2) is `notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub`), Theorem 2.19
(`\label{matrix2}`, lines 528–687), and the cited matrix theorems of Călugăreanu–Lam and
Bien–Danchev–Ramezan-Nassab (lines 463, 473, 500, 691).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_19882

/-! ### 1. Matrix Jacobson radical and elementary transvection units -/

section MatrixJacobsonAndTransvections

/-- Over any associative unital ring $R$, a matrix $A \in \mathbb{M}_n(R)$ belongs to the Jacobson
radical $\mathrm{J}(\mathbb{M}_n(R))$ if and only if every entry $A_{ij}$ belongs to
$\mathrm{J}(R)$. -/
@[simp, grind =]
theorem mem_jacobson_matrix_iff {R : Type*} [Ring R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) ↔ ∀ i j : Fin n, A i j ∈ Ring.jacobson R := by
  refine ⟨fun hAJ i j ↦ ?_, fun hA ↦ ?_⟩
  · refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun r ↦ ?_
    let C : Matrix (Fin n) (Fin n) R := Matrix.single j i r * A * Matrix.single j j (1 : R)
    have hCJ : C ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) :=
      (Ring.jacobson _).mul_mem_right (Matrix.single j j 1)
        ((Ring.jacobson _).mul_mem_left (Matrix.single j i r) hAJ)
    have hC_eq : C = Matrix.single j j (r * A i j) := by simp [C, Matrix.single_mul_mul_single]
    obtain ⟨U, hU⟩ : IsUnit (1 + Matrix.single j j (r * A i j)) := by
      simpa [hC_eq] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hCJ 1
    let W : Matrix (Fin n) (Fin n) R := ((U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : _)
    have hmul_r : ((1 + Matrix.single j j (r * A i j)) * W) j j = 1 := by
      rw [← hU, Units.mul_inv, Matrix.one_apply_eq]
    have hmul_l : (W * (1 + Matrix.single j j (r * A i j))) j j = 1 := by
      rw [← hU, Units.inv_mul, Matrix.one_apply_eq]
    have hr1 : (1 + r * A i j) * W j j = 1 := by
      rw [add_mul, one_mul]; simpa [Matrix.add_mul, Matrix.single_mul_apply_same] using hmul_r
    have hl1 : W j j * (1 + r * A i j) = 1 := by
      rw [mul_add, mul_one]; simpa [Matrix.mul_add, Matrix.mul_single_apply_same] using hmul_l
    exact ⟨⟨1 + r * A i j, W j j, hr1, hl1⟩, rfl⟩
  · refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun B ↦
      Matrix.isUnit_one_add_of_mem_jacobson fun i j ↦ ?_
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem (Ring.jacobson R) fun k _ ↦
      (Ring.jacobson R).mul_mem_left (B i k) (hA k j)

/-- Canonical ring isomorphism
$\mathbb{M}_n(R) / \mathrm{J}(\mathbb{M}_n(R)) \simeq \mathbb{M}_n(R / \mathrm{J}(R))$ sending the
residue class of $A$ to entrywise reduction modulo $\mathrm{J}(R)$. -/
noncomputable def matrixQuotientJacobsonRingEquiv (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R) ≃+*
      Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R) :=
  let I := Ring.jacobson (Matrix (Fin n) (Fin n) R)
  let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  let liftHom : Matrix (Fin n) (Fin n) R ⧸ I →+* Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R) :=
    Ideal.Quotient.lift I π.mapMatrix fun A hA ↦ by
      ext i j; exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_jacobson_matrix_iff.mp hA i j)
  { liftHom with
    invFun M := Ideal.Quotient.mk I
      (Matrix.of fun i j ↦ Function.surjInv Ideal.Quotient.mk_surjective (M i j))
    left_inv x := by
      obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.Quotient.eq.mpr (mem_jacobson_matrix_iff.mpr fun i j ↦ ?_)
      rw [Matrix.sub_apply, Matrix.of_apply, ← Ideal.Quotient.eq]
      exact Function.surjInv_eq Ideal.Quotient.mk_surjective (π (A i j))
    right_inv M := by
      ext i j
      change π (Function.surjInv Ideal.Quotient.mk_surjective (M i j)) = M i j
      exact Function.surjInv_eq Ideal.Quotient.mk_surjective (M i j) }

/-- Evaluation of `matrixQuotientJacobsonRingEquiv` on the residue class of a matrix $A$. -/
@[simp, grind =]
theorem matrixQuotientJacobsonRingEquiv_mk {R : Type*} [Ring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matrixQuotientJacobsonRingEquiv R n
        (Ideal.Quotient.mk (Ring.jacobson (Matrix (Fin n) (Fin n) R)) A) =
      A.map (Ideal.Quotient.mk (Ring.jacobson R)) := by rfl

/-- Elementary transvection unit $T_{ij}(\alpha) = I_n + \alpha E_{ij} \in \mathrm{GL}_n(R)$ for
distinct indices $i \neq j$ and $\alpha \in R$, with inverse $I_n - \alpha E_{ij}$. -/
@[expose]
def transvectionUnit {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (α : R) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := 1 + Matrix.single i j α
  inv := 1 + Matrix.single i j (-α)
  val_inv := by
    rw [add_mul, one_mul, mul_add, mul_one,
      Matrix.single_mul_single_of_ne α i j i hij.symm (-α), add_zero, add_assoc,
      ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    rw [add_mul, one_mul, mul_add, mul_one,
      Matrix.single_mul_single_of_ne (-α) i j i hij.symm α, add_zero, add_assoc,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

/-- Underlying matrix of `transvectionUnit i j hij α`. -/
@[simp, grind =]
theorem transvectionUnit_val {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (α : R) :
    ((transvectionUnit i j hij α : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      1 + Matrix.single i j α := rfl

/-- Underlying matrix of the inverse of `transvectionUnit i j hij α`. -/
@[simp, grind =]
theorem transvectionUnit_inv_val {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (α : R) :
    (((transvectionUnit i j hij α)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      1 + Matrix.single i j (-α) := rfl

/-- Over any ring $R$, if $x - y$ is a unit and $b \notin \mathrm{J}(R)$, then for every $a \in R$
at least one of $a + x b$ and $a + y b$ lies outside $\mathrm{J}(R)$. -/
theorem notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub {R : Type*} [Ring R] {x y : R}
    (hxy : IsUnit (x - y)) (a : R) {b : R} (hb : b ∉ Ring.jacobson R) :
    a + x * b ∉ Ring.jacobson R ∨ a + y * b ∉ Ring.jacobson R := by
  by_contra! h; obtain ⟨u, hu⟩ := hxy
  have hsub : (x - y) * b ∈ Ring.jacobson R := by
    simpa [sub_mul] using (Ring.jacobson R).sub_mem h.1 h.2
  have hmul := (Ring.jacobson R).mul_mem_left ((u⁻¹ : Rˣ) : R) (hu ▸ hsub)
  rw [← mul_assoc, Units.inv_mul, one_mul] at hmul; exact hb hmul

private def conjMatrixRingEquiv {R : Type*} [Ring R] {n : ℕ}
    (W : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R where
  toFun A := (W : Matrix (Fin n) (Fin n) R) * A * ((W⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : _)
  invFun A := ((W⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : _) * A * (W : Matrix (Fin n) (Fin n) R)
  left_inv A := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]
  map_mul' A B := by simp [mul_assoc]
  map_add' A B := by simp [mul_add, add_mul]

private lemma conj_transvectionUnit_eq {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquiv (transvectionUnit i j hij α) A =
      A + Matrix.single i j α * A + A * Matrix.single i j (-α) +
        Matrix.single i j (α * A j i * (-α)) := by
  change (1 + Matrix.single i j α) * A * (1 + Matrix.single i j (-α)) = _
  rw [add_mul, one_mul, mul_add, mul_one, add_mul, Matrix.single_mul_mul_single]; abel

private lemma conj_transvectionUnit_apply_left {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquiv (transvectionUnit i j hij α) A i i = A i i + α * A j i := by
  rw [conj_transvectionUnit_eq]; simp [hij, hij.symm]

private lemma conj_transvectionUnit_apply_right {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquiv (transvectionUnit i j hij α) A j j = A j j - A j i * α := by
  rw [conj_transvectionUnit_eq]; simp [hij, hij.symm, sub_eq_add_neg]

private lemma conj_transvectionUnit_apply_diag_of_ne {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (α : R) (A : Matrix (Fin n) (Fin n) R) {k : Fin n} (hki : k ≠ i)
    (hkj : k ≠ j) :
    conjMatrixRingEquiv (transvectionUnit i j hij α) A k k = A k k := by
  rw [conj_transvectionUnit_eq]; simp [hki, hki.symm, hkj]

private lemma conj_transvectionUnit_apply_rev {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquiv (transvectionUnit i j hij α) A j i = A j i := by
  rw [conj_transvectionUnit_eq]; simp [hij, hij.symm]

private lemma conj_transvectionUnit_one_apply_same {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquiv (transvectionUnit i j hij (1 : R)) A i j =
      A j j - A i i + A i j - A j i := by
  rw [conj_transvectionUnit_eq]
  simp only [Matrix.add_apply, Matrix.single_mul_apply_same, one_mul,
    Matrix.mul_single_apply_same, mul_neg, mul_one, Matrix.single_apply_same]
  abel

end MatrixJacobsonAndTransvections

/-! ### 2. Block-triangular nilpotent and torsion-unit decompositions -/

section BlockDecompositions

private lemma exists_pow_fromBlocks_upper {R : Type*} [Ring R] {m k : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (C : Matrix (Fin m) (Fin k) R)
    (D : Matrix (Fin k) (Fin k) R) :
    ∀ r : ℕ, ∃ Cr : Matrix (Fin m) (Fin k) R,
      (Matrix.fromBlocks B C 0 D) ^ r = Matrix.fromBlocks (B ^ r) Cr 0 (D ^ r)
  | 0 => ⟨0, by simp⟩
  | r + 1 => by
    obtain ⟨Cr, hr⟩ := exists_pow_fromBlocks_upper B C D r
    exact ⟨B ^ r * C + Cr * D, by rw [pow_succ, hr, Matrix.fromBlocks_multiply]; simp [pow_succ]⟩

/-- An upper-triangular $2 \times 2$ block matrix whose diagonal blocks are nilpotent is nilpotent
for every upper-right block $C$. -/
theorem isNilpotent_fromBlocks_upper {R : Type*} [Ring R] {m k : ℕ}
    {B : Matrix (Fin m) (Fin m) R} {D : Matrix (Fin k) (Fin k) R}
    (C : Matrix (Fin m) (Fin k) R) (hB : IsNilpotent B) (hD : IsNilpotent D) :
    IsNilpotent (Matrix.fromBlocks B C 0 D) := by
  obtain ⟨p, hBp⟩ := hB; obtain ⟨q, hDq⟩ := hD
  obtain ⟨Cp, hp⟩ := exists_pow_fromBlocks_upper B C D p
  obtain ⟨Cq, hq⟩ := exists_pow_fromBlocks_upper B C D q
  exact ⟨p + q, by rw [pow_add, hp, hq, hBp, hDq, Matrix.fromBlocks_multiply]; simp⟩

/-- A lower-triangular $2 \times 2$ block matrix whose diagonal blocks are units is a unit for
every lower-left block $D$. -/
theorem isUnit_fromBlocks_lower {R : Type*} [Ring R] {m k : ℕ}
    (U_B : (Matrix (Fin m) (Fin m) R)ˣ) (U_E : (Matrix (Fin k) (Fin k) R)ˣ)
    (D : Matrix (Fin k) (Fin m) R) :
    ∃ U : (Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R)ˣ,
      (U : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) =
        Matrix.fromBlocks (U_B : Matrix (Fin m) (Fin m) R) 0 D
          (U_E : Matrix (Fin k) (Fin k) R) := by
  let b : Matrix (Fin m) (Fin m) R := U_B
  let bi : Matrix (Fin m) (Fin m) R := (U_B⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ)
  let e : Matrix (Fin k) (Fin k) R := U_E
  let ei : Matrix (Fin k) (Fin k) R := (U_E⁻¹ : (Matrix (Fin k) (Fin k) R)ˣ)
  have h1 : D * bi + e * -(ei * D * bi) = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc e (ei * D) bi, ← Matrix.mul_assoc e ei D]
    have he : e * ei = 1 := Units.mul_inv U_E
    rw [he, Matrix.one_mul, add_neg_cancel]
  have h2 : -(ei * D * bi) * b + ei * D = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc (ei * D) bi b]
    have hb : bi * b = 1 := Units.inv_mul U_B
    rw [hb, Matrix.mul_one, neg_add_cancel]
  refine ⟨⟨Matrix.fromBlocks b 0 D e, Matrix.fromBlocks bi 0 (-(ei * D * bi)) ei, ?_, ?_⟩, rfl⟩
  · rw [Matrix.fromBlocks_multiply, h1]; simp [b, bi, e, ei]
  · rw [Matrix.fromBlocks_multiply, h2]; simp [b, bi, e, ei]

private lemma exists_pow_fromBlocks_lower {R : Type*} [Ring R] {m k : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin k) (Fin m) R)
    (E : Matrix (Fin k) (Fin k) R) :
    ∀ r : ℕ, ∃ Dr : Matrix (Fin k) (Fin m) R,
      (Matrix.fromBlocks B 0 D E) ^ r = Matrix.fromBlocks (B ^ r) 0 Dr (E ^ r)
  | 0 => ⟨0, by simp⟩
  | r + 1 => by
    obtain ⟨Dr, hr⟩ := exists_pow_fromBlocks_lower B D E r
    exact ⟨Dr * B + E ^ r * D, by rw [pow_succ, hr, Matrix.fromBlocks_multiply]; simp [pow_succ]⟩

private lemma ringChar_pos_of_ringHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hchar : 0 < ringChar R) : 0 < ringChar S := by
  have hcast : ((ringChar R : ℕ) : S) = 0 := by
    rw [← map_natCast f, ringChar.Nat.cast_ringChar, map_zero]
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hchar.ne' ((ringChar.spec S _).mp hcast))

/-- Over any ring $R$ of positive characteristic, a lower-triangular $2 \times 2$ block matrix
whose diagonal blocks are torsion units is itself a torsion unit. -/
theorem isOfFinOrder_fromBlocks_lower {R : Type*} [Ring R] {m k : ℕ}
    (hchar : 0 < ringChar R)
    (U_B : (Matrix (Fin m) (Fin m) R)ˣ) (U_E : (Matrix (Fin k) (Fin k) R)ˣ)
    (D : Matrix (Fin k) (Fin m) R)
    (hUB : IsOfFinOrder U_B) (hUE : IsOfFinOrder U_E) :
    ∃ U : (Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R)ˣ,
      IsOfFinOrder U ∧
      (U : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) =
        Matrix.fromBlocks (U_B : Matrix (Fin m) (Fin m) R) 0 D
          (U_E : Matrix (Fin k) (Fin k) R) := by
  obtain ⟨U, hU_val⟩ := isUnit_fromBlocks_lower U_B U_E D
  obtain ⟨rB, hrB_pos, hUB_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hUB
  obtain ⟨rE, hrE_pos, hUE_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hUE
  let r : ℕ := rB * rE
  have hr_pos : 0 < r := mul_pos hrB_pos hrE_pos
  obtain ⟨Dr, hUr⟩ := exists_pow_fromBlocks_lower (U_B : Matrix _ _ R) D (U_E : Matrix _ _ R) r
  have hUB_r : (U_B : Matrix (Fin m) (Fin m) R) ^ r = 1 := by
    rw [show r = rB * rE from rfl, pow_mul, ← Units.val_pow_eq_pow_val, hUB_pow, Units.val_one,
      one_pow]
  have hUE_r : (U_E : Matrix (Fin k) (Fin k) R) ^ r = 1 := by
    rw [show r = rB * rE from rfl, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hUE_pow,
      Units.val_one, one_pow]
  have hnil : IsNilpotent (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) 0 Dr
      (0 : Matrix (Fin k) (Fin k) R)) := ⟨2, by rw [sq, Matrix.fromBlocks_multiply]; simp⟩
  have hcharM : 0 < ringChar (Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) :=
    ringChar_pos_of_ringHom (Matrix.scalar (Fin m ⊕ Fin k)) hchar
  obtain ⟨V, hV_fin, hV_val⟩ := isOfFinOrder_unit_one_add_of_ringChar_pos hcharM hnil
  have hUr_eq : U ^ r = V := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, hU_val, hUr, hUB_r, hUE_r, hV_val, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_add]; simp
  obtain ⟨s, hs_pos, hVs⟩ := isOfFinOrder_iff_pow_eq_one.mp hV_fin
  exact ⟨U, isOfFinOrder_iff_pow_eq_one.mpr ⟨r * s, mul_pos hr_pos hs_pos,
    by rw [pow_mul, hUr_eq, hVs]⟩, hU_val⟩

/-- If the diagonal blocks $B$ and $E$ of a $2 \times 2$ block matrix are fine elements, then
$\begin{pmatrix} B & C \\ D & E \end{pmatrix}$ is a fine element for any off-diagonal blocks
$C, D$. -/
theorem isFineElement_fromBlocks {R : Type*} [Ring R] {m k : ℕ}
    {B : Matrix (Fin m) (Fin m) R} {E : Matrix (Fin k) (Fin k) R}
    (C : Matrix (Fin m) (Fin k) R) (D : Matrix (Fin k) (Fin m) R)
    (hB : IsFineElement B) (hE : IsFineElement E) :
    IsFineElement (Matrix.fromBlocks B C D E) := by
  obtain ⟨UB, NB, hNB, hB_eq⟩ := isFineElement_iff.mp hB
  obtain ⟨UE, NE, hNE, hE_eq⟩ := isFineElement_iff.mp hE
  obtain ⟨U, hU_val⟩ := isUnit_fromBlocks_lower UB UE D
  refine isFineElement_iff.mpr
    ⟨U, Matrix.fromBlocks NB C 0 NE, isNilpotent_fromBlocks_upper C hNB hNE, ?_⟩
  rw [hU_val, Matrix.fromBlocks_add, hB_eq, hE_eq, zero_add, add_zero]

/-- Over a ring $R$ of positive characteristic, if the diagonal blocks $B$ and $E$ of a
$2 \times 2$ block matrix are $t$-fine elements, then
$\begin{pmatrix} B & C \\ D & E \end{pmatrix}$ is a $t$-fine element for any off-diagonal blocks
$C, D$. -/
theorem isTFineElement_fromBlocks {R : Type*} [Ring R] {m k : ℕ}
    (hchar : 0 < ringChar R)
    {B : Matrix (Fin m) (Fin m) R} {E : Matrix (Fin k) (Fin k) R}
    (C : Matrix (Fin m) (Fin k) R) (D : Matrix (Fin k) (Fin m) R)
    (hB : IsTFineElement B) (hE : IsTFineElement E) :
    IsTFineElement (Matrix.fromBlocks B C D E) := by
  obtain ⟨UB, hUB, NB, hNB, hB_eq⟩ := isTFineElement_iff.mp hB
  obtain ⟨UE, hUE, NE, hNE, hE_eq⟩ := isTFineElement_iff.mp hE
  obtain ⟨U, hU_fin, hU_val⟩ := isOfFinOrder_fromBlocks_lower hchar UB UE D hUB hUE
  refine isTFineElement_iff.mpr
    ⟨U, hU_fin, Matrix.fromBlocks NB C 0 NE, isNilpotent_fromBlocks_upper C hNB hNE, ?_⟩
  rw [hU_val, Matrix.fromBlocks_add, hB_eq, hE_eq, zero_add, add_zero]

private def matrixFinOneRingEquiv (R : Type*) [Ring R] : Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun A := A 0 0
  invFun r := Matrix.of fun _ _ ↦ r
  left_inv A := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  right_inv _ := rfl
  map_mul' A B := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

private lemma nontrivial_matrix_of_pos {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    Nontrivial (Matrix (Fin n) (Fin n) R) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) (by simpa using congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩)⟩⟩

private lemma exists_reindex_fromBlocks_of_lt {R : Type*} [Ring R] {n : ℕ} {S : Set R}
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (hij : i < j) (hi : A i i ∈ S) (hj : A j j ∈ S) :
    ∃ (m k : ℕ) (_ : 0 < m) (_ : m < n) (_ : 0 < k) (_ : k < n)
      (e : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R),
      (∃ t : Fin m, (e A).toBlocks₁₁ t t ∈ S) ∧ (∃ t : Fin k, (e A).toBlocks₂₂ t t ∈ S) := by
  let m : ℕ := i.1 + 1
  let k : ℕ := n - m
  have hm_lt : m < n := by have := j.2; have : i.1 < j.1 := hij; omega
  have hmk : m + k = n := by omega
  let eqv : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  refine ⟨m, k, Nat.succ_pos i.1, hm_lt, by omega, by omega,
    Matrix.reindexRingEquiv R eqv.symm, ?_, ?_⟩
  · refine ⟨⟨i.1, Nat.lt_succ_self i.1⟩, ?_⟩
    have he : eqv (Sum.inl ⟨i.1, Nat.lt_succ_self i.1⟩) = i := Fin.ext (by simp [eqv])
    simpa [Matrix.toBlocks₁₁, he] using hi
  · refine ⟨⟨j.1 - m, by have := j.2; omega⟩, ?_⟩
    have he : eqv (Sum.inr ⟨j.1 - m, by have := j.2; omega⟩) = j := by
      have : i.1 < j.1 := hij; exact Fin.ext (by simp [eqv, m]; omega)
    simpa [Matrix.toBlocks₂₂, he] using hj

private lemma isFineElement_of_diag_split {R : Type*} [Ring R] {n : ℕ} (S : Set R)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∈ S) → IsFineElement B)
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (hij : i < j)
    (hi : A i i ∈ S) (hj : A j j ∈ S) : IsFineElement A := by
  obtain ⟨m, k, hm_pos, hm_lt, hk_pos, hk_lt, e, hB, hE⟩ :=
    exists_reindex_fromBlocks_of_lt hij hi hj
  refine (RingEquiv.isFineElement_iff e).mp ?_
  rw [← Matrix.fromBlocks_toBlocks (e A)]
  exact isFineElement_fromBlocks (e A).toBlocks₁₂ (e A).toBlocks₂₁
    (ih m hm_pos hm_lt _ hB) (ih k hk_pos hk_lt _ hE)

private lemma isTFineElement_of_diag_split {R : Type*} [Ring R] (hchar : 0 < ringChar R) {n : ℕ}
    (S : Set R)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∈ S) → IsTFineElement B)
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (hij : i < j)
    (hi : A i i ∈ S) (hj : A j j ∈ S) : IsTFineElement A := by
  obtain ⟨m, k, hm_pos, hm_lt, hk_pos, hk_lt, e, hB, hE⟩ :=
    exists_reindex_fromBlocks_of_lt hij hi hj
  refine (RingEquiv.isTFineElement_iff e).mp ?_
  rw [← Matrix.fromBlocks_toBlocks (e A)]
  exact isTFineElement_fromBlocks hchar (e A).toBlocks₁₂ (e A).toBlocks₂₁
    (ih m hm_pos hm_lt _ hB) (ih k hk_pos hk_lt _ hE)

end BlockDecompositions

/-! ### 3. Generalized $t$-fine matrix rings over algebras over fields with $|F| \ge 3$ -/

section GeneralizedTFineMatrixAlgebra

private lemma isTFineElement_of_subcase_2_1 {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hchar : 0 < ringChar R) {x₀ : F} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {n : ℕ} (hn2 : 2 ≤ n)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∉ Ring.jacobson R) → IsTFineElement B)
    {A : Matrix (Fin n) (Fin n) R}
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ Ring.jacobson R)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ ∉ Ring.jacobson R) : IsTFineElement A := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
  have hsub : IsUnit ((1 : R) - algebraMap F R x₀) := by
    simpa using (IsUnit.mk0 (1 - x₀) (sub_ne_zero.mpr hx₀1.symm)).map (algebraMap F R)
  obtain ⟨c, hc_unit, hc_notJ⟩ :
      ∃ c : R, IsUnit c ∧ A i0 i0 + c * A i1 i0 ∉ Ring.jacobson R := by
    rcases notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub hsub (A i0 i0) h10 with h1 | h2
    · exact ⟨1, isUnit_one, h1⟩
    · exact ⟨algebraMap F R x₀, (IsUnit.mk0 x₀ hx₀0).map (algebraMap F R), h2⟩
  let φ := conjMatrixRingEquiv (transvectionUnit i0 i1 hi01.ne c)
  have hφ0 : φ A i0 i0 ∉ Ring.jacobson R := by
    simpa [φ, conj_transvectionUnit_apply_left] using hc_notJ
  have hφ1 : φ A i1 i1 ∉ Ring.jacobson R := by
    rw [show φ A i1 i1 = A i1 i1 - A i1 i0 * c from
      conj_transvectionUnit_apply_right i0 i1 hi01.ne c A]
    intro hmem; obtain ⟨u, rfl⟩ := hc_unit
    have hmulJ : A i1 i0 * (u : R) ∈ Ring.jacobson R := by
      simpa [i1] using (Ring.jacobson R).sub_mem h11 hmem
    have h10J := (Ring.jacobson R).mul_mem_right ((u⁻¹ : Rˣ) : R) hmulJ
    rw [mul_assoc, Units.mul_inv, mul_one] at h10J; exact h10 h10J
  exact (RingEquiv.isTFineElement_iff φ).mp
    (isTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih hi01 hφ0 hφ1)

private lemma isTFineElement_of_subcase_2_2 {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hchar : 0 < ringChar R) {x₀ : F} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {n : ℕ} (hn2 : 2 ≤ n)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∉ Ring.jacobson R) → IsTFineElement B)
    {A : Matrix (Fin n) (Fin n) R}
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ Ring.jacobson R)
    (h01 : A ⟨0, by omega⟩ ⟨1, by omega⟩ ∉ Ring.jacobson R) : IsTFineElement A := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
  have hsub : IsUnit ((-1 : R) - -(algebraMap F R x₀)) := by
    have heq : (-1 : R) - -(algebraMap F R x₀) = algebraMap F R (x₀ - 1) := by simp; abel
    exact heq ▸ (IsUnit.mk0 (x₀ - 1) (sub_ne_zero.mpr hx₀1)).map (algebraMap F R)
  obtain ⟨y, hy0, hc_notJ⟩ :
      ∃ y : F, y ≠ 0 ∧ A i0 i0 - A i0 i1 * algebraMap F R y ∉ Ring.jacobson R := by
    rcases notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub hsub (A i0 i0) h01 with h1 | h2
    · exact ⟨1, one_ne_zero, by simpa [sub_eq_add_neg] using h1⟩
    · refine ⟨x₀, hx₀0, ?_⟩
      rw [← Algebra.commutes x₀ (A i0 i1)]; simpa [sub_eq_add_neg, neg_mul] using h2
  let c : R := algebraMap F R y
  let φ := conjMatrixRingEquiv (transvectionUnit i1 i0 hi01.ne' c)
  have hφ0 : φ A i0 i0 ∉ Ring.jacobson R := by
    simpa [φ, c, conj_transvectionUnit_apply_right] using hc_notJ
  have hφ1 : φ A i1 i1 ∉ Ring.jacobson R := by
    rw [show φ A i1 i1 = A i1 i1 + c * A i0 i1 from
      conj_transvectionUnit_apply_left i1 i0 hi01.ne' c A]
    intro hmem; obtain ⟨u, hu⟩ : IsUnit c := (IsUnit.mk0 y hy0).map (algebraMap F R)
    have hmulJ : c * A i0 i1 ∈ Ring.jacobson R := by
      simpa [i1] using (Ring.jacobson R).sub_mem hmem h11
    have h01J := (Ring.jacobson R).mul_mem_left ((u⁻¹ : Rˣ) : R) (hu ▸ hmulJ)
    rw [← mul_assoc, Units.inv_mul, one_mul] at h01J; exact h01 h01J
  exact (RingEquiv.isTFineElement_iff φ).mp
    (isTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih hi01 hφ0 hφ1)

/-- Let $F$ be a field with $|F| \ge 3$ and let $R$ be a generalized $t$-fine $F$-algebra. Then
for every positive integer $n$, the matrix ring $\mathbb{M}_n(R)$ is also generalized $t$-fine. -/
theorem isGeneralizedTFineRing_matrix_of_algebra {F R : Type*} [Field F] [Ring R] [Algebra F R]
    [IsGeneralizedTFineRing R] (hF : 3 ≤ ENat.card F) {n : ℕ} (hn : 0 < n) :
    IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) R) := by
  have : Nontrivial R := IsGeneralizedTFineRing.nontrivial R
  have hchar : 0 < ringChar R := ringChar_pos_of_isGeneralizedTFineRing
  obtain ⟨x₀, hx₀0, hx₀1⟩ := ENat.exists_ne_ne_of_three_le hF (0 : F) (1 : F)
  induction n using Nat.strong_induction_on with
  | ind n ih_ring =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1
      exact (RingEquiv.isGeneralizedTFineRing_iff (matrixFinOneRingEquiv R)).mpr inferInstance
    · refine isGeneralizedTFineRing_iff.mpr ⟨nontrivial_matrix_of_pos hn, fun A hAJ ↦ ?_⟩
      have ih_elem : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
          (∃ t : Fin m, B t t ∉ Ring.jacobson R) → IsTFineElement B := fun m hm_pos hm_lt B hB ↦ by
        obtain ⟨t, ht⟩ := hB
        exact ((isGeneralizedTFineRing_iff.mp (ih_ring m hm_lt hm_pos)).2 B) fun hBJ ↦
          ht (mem_jacobson_matrix_iff.mp hBJ t t)
      by_cases h_all : ∀ i : Fin n, A i i ∈ Ring.jacobson R
      · obtain ⟨i, j, hij_notJ⟩ : ∃ i j : Fin n, A i j ∉ Ring.jacobson R := by
          by_contra! hmem; exact hAJ (mem_jacobson_matrix_iff.mpr hmem)
        have hij : i ≠ j := fun h ↦ hij_notJ (h ▸ h_all i)
        let φ := conjMatrixRingEquiv (transvectionUnit j i hij.symm (1 : R))
        have hφj : φ A j j ∉ Ring.jacobson R := by
          rw [show φ A j j = A j j + 1 * A i j from
            conj_transvectionUnit_apply_left j i hij.symm (1 : R) A, one_mul]
          exact fun hmem ↦ hij_notJ (by simpa using (Ring.jacobson R).sub_mem hmem (h_all j))
        have hφi : φ A i i ∉ Ring.jacobson R := by
          rw [show φ A i i = A i i - A i j * 1 from
            conj_transvectionUnit_apply_right j i hij.symm (1 : R) A, mul_one]
          exact fun hmem ↦ hij_notJ (by simpa using (Ring.jacobson R).sub_mem (h_all i) hmem)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (RingEquiv.isTFineElement_iff φ).mp
            (isTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih_elem hlt hφi hφj)
        · exact (RingEquiv.isTFineElement_iff φ).mp
            (isTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih_elem hgt hφj hφi)
      · push Not at h_all; obtain ⟨i₀, hi₀⟩ := h_all
        by_cases h_two : ∃ j : Fin n, j ≠ i₀ ∧ A j j ∉ Ring.jacobson R
        · obtain ⟨j, hji₀, hj⟩ := h_two
          rcases lt_or_gt_of_ne hji₀ with hlt | hgt
          · exact isTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih_elem hlt hj hi₀
          · exact isTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih_elem hgt hi₀ hj
        · push Not at h_two
          let i0 : Fin n := ⟨0, by omega⟩
          let i1 : Fin n := ⟨1, by omega⟩
          have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
          let σ := Equiv.swap i0 i₀
          let B : Matrix (Fin n) (Fin n) R := Matrix.reindexRingEquiv R σ A
          suffices hB_fine : IsTFineElement B from
            (RingEquiv.isTFineElement_iff (Matrix.reindexRingEquiv R σ)).mp hB_fine
          have hB00 : B i0 i0 ∉ Ring.jacobson R := by simpa [B, σ] using hi₀
          have hBkk : ∀ k : Fin n, k ≠ i0 → B k k ∈ Ring.jacobson R := fun k hk ↦ by
            have hσk : σ.symm k ≠ i₀ := fun h ↦ hk (by simpa [σ] using congrArg σ h)
            simpa [B] using h_two (σ.symm k) hσk
          have hB11 : B i1 i1 ∈ Ring.jacobson R := hBkk i1 hi01.ne'
          by_cases hB10 : B i1 i0 ∉ Ring.jacobson R
          · exact isTFineElement_of_subcase_2_1 hchar hx₀0 hx₀1 hn2 ih_elem hB11 hB10
          · push Not at hB10
            by_cases hB01 : B i0 i1 ∉ Ring.jacobson R
            · exact isTFineElement_of_subcase_2_2 hchar hx₀0 hx₀1 hn2 ih_elem hB11 hB01
            · push Not at hB01
              let ψ := conjMatrixRingEquiv (transvectionUnit i1 i0 hi01.ne' (1 : R))
              have hψ11 : ψ B i1 i1 ∈ Ring.jacobson R := by
                rw [show ψ B i1 i1 = B i1 i1 + 1 * B i0 i1 from
                  conj_transvectionUnit_apply_left i1 i0 hi01.ne' (1 : R) B, one_mul]
                exact (Ring.jacobson R).add_mem hB11 hB01
              have hψ10 : ψ B i1 i0 ∉ Ring.jacobson R := by
                rw [show ψ B i1 i0 = B i0 i0 - B i1 i1 + B i1 i0 - B i0 i1 from
                  conj_transvectionUnit_one_apply_same i1 i0 hi01.ne' B]
                intro hmem
                have hrest : B i1 i1 - B i1 i0 + B i0 i1 ∈ Ring.jacobson R :=
                  (Ring.jacobson R).add_mem ((Ring.jacobson R).sub_mem hB11 hB10) hB01
                exact hB00 (by simpa using (Ring.jacobson R).add_mem hmem hrest)
              exact (RingEquiv.isTFineElement_iff ψ).mp
                (isTFineElement_of_subcase_2_1 hchar hx₀0 hx₀1 hn2 ih_elem hψ11 hψ10)

end GeneralizedTFineMatrixAlgebra

/-! ### 4. Unconditional fine and $t$-fine matrix rings -/

section UnconditionalFineAndTFineMatrix

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z

/-- The $2 \times 2$ matrix ring $\mathbb{M}_2(\mathbb{F}_2)$ over `ZMod 2` is a $t$-fine ring. -/
theorem isTFineRing_matrix_two_zmod_two : IsTFineRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine isTFineRing_iff.mpr ⟨nontrivial_matrix_of_pos (by decide), fun A hA ↦ ?_⟩
  suffices hex : ∃ N : Matrix (Fin 2) (Fin 2) (ZMod 2), N ^ 2 = 0 ∧ (A - N).det = 1 by
    obtain ⟨N, hN2, hdet⟩ := hex
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (A - N)).mpr (hdet ▸ isUnit_one)
    exact isTFineElement_iff.mpr
      ⟨U, isOfFinOrder_of_finite U, N, ⟨2, hN2⟩, by rw [hU, sub_add_cancel]⟩
  rcases zmod_two_eq_zero_or_one A.det with hd | hd
  · have hdet0 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rwa [Matrix.det_fin_two] at hd
    rcases zmod_two_eq_zero_or_one (A 1 0) with h10 | h10
    · rcases zmod_two_eq_zero_or_one (A 0 1) with h01 | h01
      · let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
        have hJ2 : J ^ 2 = 0 := by
          ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [J, Matrix.of_apply, Matrix.zero_apply]; decide
        refine ⟨J, hJ2, ?_⟩
        have had0 : A 0 0 * A 1 1 = 0 := by simpa [h01, h10] using hdet0
        have had_sum : A 0 0 + A 1 1 = 1 := by
          rcases zmod_two_eq_zero_or_one (A 0 0) with ha | ha <;>
            rcases zmod_two_eq_zero_or_one (A 1 1) with hd' | hd'
          · exfalso; apply hA; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd', h01, h10]
          · simp [ha, hd']
          · simp [ha, hd']
          · exfalso; simp [ha, hd'] at had0
        rw [Matrix.det_fin_two]; simp only [J, Matrix.sub_apply, Matrix.of_apply]
        calc (A 0 0 - 1) * (A 1 1 - 1) - (A 0 1 - 1) * (A 1 0 - 1)
            = A 0 0 * A 1 1 - (A 0 0 + A 1 1) := by rw [h01, h10]; ring
          _ = 1 := by rw [had0, had_sum]; decide
      · refine ⟨Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ZMod 2),
          by rw [sq]; exact Matrix.single_mul_single_of_ne (1 : ZMod 2) 1 0 1 (by decide) 1, ?_⟩
        have hsub : (A - Matrix.single 1 0 1).det = A 0 0 * A 1 1 - A 0 1 * (A 1 0 - 1) := by
          rw [Matrix.det_fin_two]; simp [Matrix.single]
        rw [hsub, show A 0 0 * A 1 1 - A 0 1 * (A 1 0 - 1) =
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) + A 0 1 by ring, hdet0, h01, zero_add]
    · refine ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2),
        by rw [sq]; exact Matrix.single_mul_single_of_ne (1 : ZMod 2) 0 1 0 (by decide) 1, ?_⟩
      have hsub : (A - Matrix.single 0 1 1).det = A 0 0 * A 1 1 - (A 0 1 - 1) * A 1 0 := by
        rw [Matrix.det_fin_two]; simp [Matrix.single]
      rw [hsub, show A 0 0 * A 1 1 - (A 0 1 - 1) * A 1 0 =
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) + A 1 0 by ring, hdet0, h10, zero_add]
  · exact ⟨0, by rw [sq, zero_mul], by simpa using hd⟩

private lemma simpleRing_annihilator_dichotomy {R : Type*} [Ring R] [IsSimpleRing R] (a : R)
    {b : R} (hb : b ≠ 0) :
    (∃ x : R, a + x * b ≠ 0 ∧ b * x ≠ 0) ∨ Nonempty (ZMod 2 ≃+* R) := by
  by_cases hex : ∃ x : R, a + x * b ≠ 0 ∧ b * x ≠ 0
  · exact Or.inl hex
  · right; push Not at hex
    have h : ∀ x : R, a + x * b = 0 ∨ b * x = 0 := fun x ↦
      or_iff_not_imp_left.mpr fun hx ↦ hex x hx
    have ha_eq : a = -b := by
      rcases h 1 with h1 | h1
      · exact eq_neg_of_add_eq_zero_left (by simpa using h1)
      · exact False.elim (hb (by simpa using h1))
    have h' : ∀ x : R, (x - 1) * b = 0 ∨ b * x = 0 := fun x ↦ by
      rw [sub_mul, one_mul, sub_eq_add_neg, add_comm, ← ha_eq]; exact h x
    let L : Ideal R :=
      { carrier := {y : R | y * b = 0}
        add_mem' := fun {y z} hy hz ↦ by change (y + z) * b = 0; rw [add_mul, hy, hz, add_zero]
        zero_mem' := zero_mul b
        smul_mem' := fun r {y} hy ↦ by change (r * y) * b = 0; rw [mul_assoc, hy, mul_zero] }
    have hL_iff : ∀ y : R, y ∈ L ↔ b * y = 0 := fun y ↦ ⟨fun hy ↦
        (h' y).resolve_left (by rw [sub_mul, hy, one_mul, zero_sub]; exact neg_ne_zero.mpr hb),
      fun hby ↦ by
        have hne : b * (1 + y) ≠ 0 := by rw [mul_add, mul_one, hby, add_zero]; exact hb
        simpa [L] using (h' (1 + y)).resolve_right hne⟩
    have : L.IsTwoSided :=
      ⟨fun {y} r hy ↦ (hL_iff (y * r)).mpr (by rw [← mul_assoc, (hL_iff y).mp hy, zero_mul])⟩
    have hL_bot : L = ⊥ := by
      rcases eq_bot_or_eq_top L.toTwoSided with hbot | htop
      · ext x; rw [← Ideal.mem_toTwoSided, hbot]; simp
      · exfalso; have h1L : (1 : R) ∈ L := Ideal.mem_toTwoSided.mp (htop ▸ TwoSidedIdeal.mem_top R)
        exact hb (by simpa [L] using h1L)
    have hx01 : ∀ x : R, x = 0 ∨ x = 1 := fun x ↦ by
      rcases h' x with hx1 | hbx
      · have hmem : x - 1 ∈ L := hx1
        rw [hL_bot, Ideal.mem_bot] at hmem; exact Or.inr (sub_eq_zero.mp hmem)
      · have hmem : x ∈ L := (hL_iff x).mpr hbx
        rw [hL_bot, Ideal.mem_bot] at hmem; exact Or.inl hmem
    have h10 : (1 : R) ≠ 0 := fun h0 ↦ hb (by rw [← one_mul b, h0, zero_mul])
    have hneg1 : (-1 : R) = 1 := (hx01 (-1)).resolve_left (neg_ne_zero.mpr h10)
    have htwo0 : ((2 : ℕ) : R) = 0 := by
      calc ((2 : ℕ) : R) = 1 + 1 := by norm_num
        _ = -1 + 1 := by nth_rw 1 [← hneg1]
        _ = 0 := neg_add_cancel 1
    have : CharP R 2 := ⟨fun d ↦ by
      refine ⟨fun hd ↦ ?_, fun ⟨q, hq⟩ ↦ by rw [hq, Nat.cast_mul, htwo0, zero_mul]⟩
      by_contra hndvd
      have hmod : d % 2 = 1 := (Nat.mod_two_eq_zero_or_one d).resolve_left
        fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hcast : ((d : ℕ) : R) = 1 := by
        rw [← Nat.div_add_mod d 2, hmod, Nat.cast_add, Nat.cast_mul, htwo0, zero_mul, zero_add,
          Nat.cast_one]
      exact h10 (hcast.symm.trans hd)⟩
    let f : ZMod 2 →+* R := ZMod.castHom dvd_rfl R
    have hinj : Function.Injective f := fun u v huv ↦ by
      rcases zmod_two_eq_zero_or_one u with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one v with rfl | rfl
      · rfl
      · exact False.elim (h10 (by rw [map_zero, map_one] at huv; exact huv.symm))
      · exact False.elim (h10 (by rw [map_one, map_zero] at huv; exact huv))
      · rfl
    have hsurj : Function.Surjective f := fun r ↦ by
      rcases hx01 r with rfl | rfl
      · exact ⟨0, map_zero f⟩
      · exact ⟨1, map_one f⟩
    exact ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

private lemma exists_ringEquiv_zmod_two_ge_three {n : ℕ} (hn3 : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0)
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ = 0)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    ∃ φ : Matrix (Fin n) (Fin n) (ZMod 2) ≃+* Matrix (Fin n) (Fin n) (ZMod 2),
      φ A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∧ φ A ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  by_cases hA12 : A i1 i2 ≠ 0
  · let φ := conjMatrixRingEquiv (transvectionUnit i2 i1 h12.symm (1 : ZMod 2))
    refine ⟨φ, ?_, ?_⟩
    · rw [show φ A i0 i0 = A i0 i0 from
        conj_transvectionUnit_apply_diag_of_ne i2 i1 h12.symm (1 : ZMod 2) A h02 h01]
      exact h00
    · rw [show φ A i1 i1 = A i1 i1 - A i1 i2 * 1 from
        conj_transvectionUnit_apply_right i2 i1 h12.symm (1 : ZMod 2) A, h11, mul_one, zero_sub]
      exact neg_ne_zero.mpr hA12
  · push Not at hA12
    by_cases hA21 : A i2 i1 ≠ 0
    · let φ := conjMatrixRingEquiv (transvectionUnit i1 i2 h12 (1 : ZMod 2))
      refine ⟨φ, ?_, ?_⟩
      · rw [show φ A i0 i0 = A i0 i0 from
          conj_transvectionUnit_apply_diag_of_ne i1 i2 h12 (1 : ZMod 2) A h01 h02]
        exact h00
      · rw [show φ A i1 i1 = A i1 i1 + 1 * A i2 i1 from
          conj_transvectionUnit_apply_left i1 i2 h12 (1 : ZMod 2) A, h11, one_mul, zero_add]
        exact hA21
    · push Not at hA21
      obtain ⟨ψ, hψ00, hψ11, hψ10, hψ20⟩ :
          ∃ ψ : Matrix (Fin n) (Fin n) (ZMod 2) ≃+* Matrix (Fin n) (Fin n) (ZMod 2),
            ψ A i0 i0 ≠ 0 ∧ ψ A i1 i1 = 0 ∧ ψ A i1 i0 ≠ 0 ∧ ψ A i2 i0 ≠ 0 := by
        by_cases hA20 : A i2 i0 ≠ 0
        · exact ⟨RingEquiv.refl _, h00, h11, h10, hA20⟩
        · push Not at hA20
          let ψ := conjMatrixRingEquiv (transvectionUnit i2 i1 h12.symm (1 : ZMod 2))
          refine ⟨ψ, ?_, ?_, ?_, ?_⟩
          · rw [show ψ A i0 i0 = A i0 i0 from
              conj_transvectionUnit_apply_diag_of_ne i2 i1 h12.symm (1 : ZMod 2) A h02 h01]
            exact h00
          · rw [show ψ A i1 i1 = A i1 i1 - A i1 i2 * 1 from
              conj_transvectionUnit_apply_right i2 i1 h12.symm (1 : ZMod 2) A,
              h11, hA12, mul_one, sub_zero]
          · change conjMatrixRingEquiv (transvectionUnit i2 i1 h12.symm (1 : ZMod 2)) A i1 i0 ≠ 0
            rw [conj_transvectionUnit_eq]; simpa [h12, h12.symm, h01] using h10
          · change conjMatrixRingEquiv (transvectionUnit i2 i1 h12.symm (1 : ZMod 2)) A i2 i0 ≠ 0
            rw [conj_transvectionUnit_eq]; simpa [hA20, hA12, h01, h12.symm] using h10
      have hval1 {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
        (zmod_two_eq_zero_or_one z).resolve_left hz
      let S : Matrix (Fin n) (Fin n) (ZMod 2) :=
        Matrix.single i0 i1 (1 : ZMod 2) + Matrix.single i0 i2 (1 : ZMod 2)
      have hS2 : S * S = 0 := by
        dsimp [S]
        rw [add_mul, mul_add, mul_add,
          Matrix.single_mul_single_of_ne (1 : ZMod 2) i0 i1 i0 h01.symm 1,
          Matrix.single_mul_single_of_ne (1 : ZMod 2) i0 i1 i0 h01.symm 1,
          Matrix.single_mul_single_of_ne (1 : ZMod 2) i0 i2 i0 h02.symm 1,
          Matrix.single_mul_single_of_ne (1 : ZMod 2) i0 i2 i0 h02.symm 1]
        simp
      let Q : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ :=
        { val := 1 + S
          inv := 1 - S
          val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, hS2, sub_zero, sub_add_cancel]
          inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, hS2, add_zero,
            add_sub_cancel_right] }
      let ω := conjMatrixRingEquiv Q
      refine ⟨ψ.trans ω, ?_, ?_⟩
      · change ((1 + S) * ψ A * (1 - S)) i0 i0 ≠ 0
        have hright : ((1 + S) * ψ A * (1 - S)) i0 i0 = ((1 + S) * ψ A) i0 i0 := by
          simp [S, mul_sub, mul_add, h01, h02]
        rw [hright]
        simp only [S, add_mul, one_mul, Matrix.add_apply, Matrix.single_mul_apply_same, one_mul]
        rw [hval1 hψ00, hval1 hψ10, hval1 hψ20]; decide
      · change ((1 + S) * ψ A * (1 - S)) i1 i1 ≠ 0
        have hleft : ∀ l : Fin n, ((1 + S) * ψ A) i1 l = ψ A i1 l := fun l ↦ by
          simp [S, add_mul, h01.symm]
        have hmulS : (((1 + S) * ψ A) * S) i1 i1 = ψ A i1 i0 := by
          simp [S, mul_add, h12, hleft]
        rw [mul_sub, mul_one, Matrix.sub_apply, hleft i1, hmulS, hψ11, zero_sub]
        exact neg_ne_zero.mpr hψ10

private lemma exists_ringEquiv_diag_ne_zero_of_isSimpleRing {R : Type*} [Ring R] [IsSimpleRing R]
    {n : ℕ} (hn2 : 2 ≤ n) {A : Matrix (Fin n) (Fin n) R} (hA : A ≠ 0) :
    (n = 2 ∧ Nonempty (ZMod 2 ≃+* R)) ∨
      ∃ φ : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R,
        ∃ i j : Fin n, i < j ∧ φ A i i ≠ 0 ∧ φ A j j ≠ 0 := by
  by_cases h_all : ∀ i : Fin n, A i i = 0
  · obtain ⟨i, j, hij_ne⟩ : ∃ i j : Fin n, A i j ≠ 0 := by
      by_contra! h0; exact hA (Matrix.ext h0)
    have hij : i ≠ j := fun h ↦ hij_ne (h ▸ h_all i)
    let φ := conjMatrixRingEquiv (transvectionUnit j i hij.symm (1 : R))
    have hφj : φ A j j ≠ 0 := by
      rw [show φ A j j = A j j + 1 * A i j from
        conj_transvectionUnit_apply_left j i hij.symm (1 : R) A, h_all j, zero_add, one_mul]
      exact hij_ne
    have hφi : φ A i i ≠ 0 := by
      rw [show φ A i i = A i i - A i j * 1 from
        conj_transvectionUnit_apply_right j i hij.symm (1 : R) A, h_all i, mul_one, zero_sub]
      exact neg_ne_zero.mpr hij_ne
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inr ⟨φ, i, j, hlt, hφi, hφj⟩
    · exact Or.inr ⟨φ, j, i, hgt, hφj, hφi⟩
  · push Not at h_all; obtain ⟨i₀, hi₀⟩ := h_all
    by_cases h_two : ∃ j : Fin n, j ≠ i₀ ∧ A j j ≠ 0
    · obtain ⟨j, hji₀, hj⟩ := h_two
      rcases lt_or_gt_of_ne hji₀ with hlt | hgt
      · exact Or.inr ⟨RingEquiv.refl _, j, i₀, hlt, hj, hi₀⟩
      · exact Or.inr ⟨RingEquiv.refl _, i₀, j, hgt, hi₀, hj⟩
    · push Not at h_two
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
      let σ0 := Matrix.reindexRingEquiv R (Equiv.swap i0 i₀)
      let B : Matrix (Fin n) (Fin n) R := σ0 A
      have hB00 : B i0 i0 ≠ 0 := by simpa [B, σ0] using hi₀
      have hBkk : ∀ k : Fin n, k ≠ i0 → B k k = 0 := fun k hk ↦ by
        have hne : (Equiv.swap i0 i₀).symm k ≠ i₀ :=
          fun h ↦ hk (by simpa using congrArg (Equiv.swap i0 i₀) h)
        simpa [B, σ0] using h_two _ hne
      suffices hstep : (n = 2 ∧ Nonempty (ZMod 2 ≃+* R)) ∨
          ∃ ψ : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R,
            ∃ i j : Fin n, i < j ∧ ψ B i i ≠ 0 ∧ ψ B j j ≠ 0 by
        rcases hstep with hleft | ⟨ψ, i, j, hij, hi, hj⟩
        · exact Or.inl hleft
        · exact Or.inr ⟨σ0.trans ψ, i, j, hij, hi, hj⟩
      have hred :
          (∃ τ : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R,
            τ B i0 i0 ≠ 0 ∧ (∀ k : Fin n, k ≠ i0 → τ B k k = 0) ∧ τ B i1 i0 ≠ 0) ∨
          (∃ ψ : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R,
            ∃ i j : Fin n, i < j ∧ ψ B i i ≠ 0 ∧ ψ B j j ≠ 0) := by
        by_cases hB10 : B i1 i0 ≠ 0
        · exact Or.inl ⟨RingEquiv.refl _, hB00, hBkk, hB10⟩
        · push Not at hB10
          let ν := conjMatrixRingEquiv (transvectionUnit i1 i0 hi01.ne' (1 : R))
          have hν00 : ν B i0 i0 = B i0 i0 - B i0 i1 := by
            simpa [ν] using conj_transvectionUnit_apply_right i1 i0 hi01.ne' (1 : R) B
          have hν11 : ν B i1 i1 = B i0 i1 := by
            rw [show ν B i1 i1 = B i1 i1 + 1 * B i0 i1 from
              conj_transvectionUnit_apply_left i1 i0 hi01.ne' (1 : R) B, hBkk i1 hi01.ne',
              zero_add, one_mul]
          have hν01 : ν B i0 i1 = B i0 i1 :=
            conj_transvectionUnit_apply_rev i1 i0 hi01.ne' (1 : R) B
          have hν10 : ν B i1 i0 = B i0 i0 - B i0 i1 := by
            rw [show ν B i1 i0 = B i0 i0 - B i1 i1 + B i1 i0 - B i0 i1 from
              conj_transvectionUnit_one_apply_same i1 i0 hi01.ne' B,
              hBkk i1 hi01.ne', hB10, sub_zero, add_zero]
          have hνkk : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → ν B k k = 0 := fun k hk0 hk1 ↦ by
            rw [show ν B k k = B k k from
              conj_transvectionUnit_apply_diag_of_ne i1 i0 hi01.ne' (1 : R) B hk1 hk0]
            exact hBkk k hk0
          by_cases hB01 : B i0 i1 = 0
          · refine Or.inl ⟨ν, by simpa [hν00, hB01] using hB00, fun k hk0 ↦ ?_,
              by simpa [hν10, hB01] using hB00⟩
            by_cases hk1 : k = i1
            · subst hk1; rw [hν11, hB01]
            · exact hνkk k hk0 hk1
          · by_cases hdiff : B i0 i0 - B i0 i1 ≠ 0
            · exact Or.inr ⟨ν, i0, i1, hi01, hν00 ▸ hdiff, hν11 ▸ hB01⟩
            · push Not at hdiff
              let μ := ν.trans (Matrix.reindexRingEquiv R (Equiv.swap i0 i1))
              refine Or.inl ⟨μ, ?_, fun k hk0 ↦ ?_, ?_⟩
              · simpa [μ, hν11] using hB01
              · by_cases hk1 : k = i1
                · subst hk1; simpa [μ] using hν00.trans hdiff
                · have hsw0 : Equiv.swap i0 i1 k ≠ i0 := fun h ↦
                    hk1 (by simpa using congrArg (Equiv.swap i0 i1) h)
                  have hsw1 : Equiv.swap i0 i1 k ≠ i1 := fun h ↦
                    hk0 (by simpa using congrArg (Equiv.swap i0 i1) h)
                  simpa [μ] using hνkk (Equiv.swap i0 i1 k) hsw0 hsw1
              · simpa [μ, hν01] using hB01
      rcases hred with ⟨τ, hτ00, hτkk, hτ10⟩ | ⟨ψ, i, j, hij, hi, hj⟩
      · rcases simpleRing_annihilator_dichotomy (τ B i0 i0) hτ10 with ⟨x, hx1, hx2⟩ | hnonempty
        · let ω := conjMatrixRingEquiv (transvectionUnit i0 i1 hi01.ne x)
          refine Or.inr ⟨τ.trans ω, i0, i1, hi01, ?_, ?_⟩
          · simpa [ω, conj_transvectionUnit_apply_left] using hx1
          · change conjMatrixRingEquiv (transvectionUnit i0 i1 hi01.ne x) (τ B) i1 i1 ≠ 0
            rw [conj_transvectionUnit_apply_right, hτkk i1 hi01.ne', zero_sub]
            exact neg_ne_zero.mpr hx2
        · obtain ⟨eR⟩ := hnonempty
          rcases eq_or_lt_of_le hn2 with rfl | hn3
          · exact Or.inl ⟨rfl, ⟨eR⟩⟩
          · let M2 : Matrix (Fin n) (Fin n) (ZMod 2) := eR.symm.mapMatrix (τ B)
            have hM00 : M2 ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 :=
              fun h0 ↦ hτ00 (by simpa [M2] using congrArg eR h0)
            have hM11 : M2 ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by
              simpa [M2] using congrArg eR.symm (hτkk i1 hi01.ne')
            have hM10 : M2 ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 :=
              fun h0 ↦ hτ10 (by simpa [M2] using congrArg eR h0)
            obtain ⟨φ2, hφ0, hφ1⟩ := exists_ringEquiv_zmod_two_ge_three hn3 hM00 hM11 hM10
            let ξ := τ.trans ((eR.symm.mapMatrix.trans φ2).trans eR.mapMatrix)
            refine Or.inr ⟨ξ, i0, i1, hi01, ?_, ?_⟩
            · exact fun h0 ↦ hφ0 (by simpa [ξ, M2] using congrArg eR.symm h0)
            · exact fun h0 ↦ hφ1 (by simpa [ξ, M2] using congrArg eR.symm h0)
      · exact Or.inr ⟨ψ, i, j, hij, hi, hj⟩

/-- **Călugăreanu–Lam fine matrix ring theorem**: if $R$ is a fine ring, then $\mathbb{M}_n(R)$ is
a fine ring for every positive integer $n$. -/
theorem IsFineRing.matrix {R : Type*} [Ring R] [IsFineRing R] {n : ℕ} (hn : 0 < n) :
    IsFineRing (Matrix (Fin n) (Fin n) R) := by
  have : Nontrivial R := IsFineRing.nontrivial R
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1; exact (RingEquiv.isFineRing_iff (matrixFinOneRingEquiv R)).mpr inferInstance
    · refine isFineRing_iff.mpr ⟨nontrivial_matrix_of_pos hn, fun A hA ↦ ?_⟩
      rcases exists_ringEquiv_diag_ne_zero_of_isSimpleRing hn2 hA with
        ⟨rfl, hnonempty⟩ | ⟨φ, i, j, hij, hi, hj⟩
      · obtain ⟨eR⟩ := hnonempty
        have hF2 : IsFineRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
          @IsTFineRing.toIsFineRing _ _ isTFineRing_matrix_two_zmod_two
        exact (isFineRing_iff.mp ((RingEquiv.isFineRing_iff eR.mapMatrix).mp hF2)).2 A hA
      · have ih_elem : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
            (∃ t : Fin m, B t t ≠ 0) → IsFineElement B := fun m hm_pos hm_lt B ⟨t, ht⟩ ↦
          (isFineRing_iff.mp (ih m hm_lt hm_pos)).2 B fun hB0 ↦ ht (by simp [hB0])
        exact (RingEquiv.isFineElement_iff φ).mp
          (isFineElement_of_diag_split {r | r ≠ 0} ih_elem hij hi hj)

/-- Over any division ring $D$ and positive integer $n$, the full matrix ring $\mathbb{M}_n(D)$ is
a fine ring. -/
theorem DivisionRing.isFineRing_matrix (D : Type*) [DivisionRing D] {n : ℕ} (hn : 0 < n) :
    IsFineRing (Matrix (Fin n) (Fin n) D) := by
  have : IsFineRing D := DivisionRing.isFineRing D
  exact IsFineRing.matrix hn

/-- Over any field $F$ and positive integer $n$, the full matrix ring $\mathbb{M}_n(F)$ is a fine
ring. -/
theorem Field.isFineRing_matrix (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    IsFineRing (Matrix (Fin n) (Fin n) F) :=
  DivisionRing.isFineRing_matrix F hn

/-- **Bien–Danchev–Ramezan-Nassab $t$-fine matrix ring theorem**: if $R$ is a $t$-fine ring, then
$\mathbb{M}_n(R)$ is a $t$-fine ring for every positive integer $n$. -/
theorem IsTFineRing.matrix {R : Type*} [Ring R] [IsTFineRing R] {n : ℕ} (hn : 0 < n) :
    IsTFineRing (Matrix (Fin n) (Fin n) R) := by
  have : Nontrivial R := IsTFineRing.nontrivial R
  have hchar : 0 < ringChar R := ringChar_pos_of_isGeneralizedTFineRing
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1; exact (RingEquiv.isTFineRing_iff (matrixFinOneRingEquiv R)).mpr inferInstance
    · refine isTFineRing_iff.mpr ⟨nontrivial_matrix_of_pos hn, fun A hA ↦ ?_⟩
      rcases exists_ringEquiv_diag_ne_zero_of_isSimpleRing hn2 hA with
        ⟨rfl, hnonempty⟩ | ⟨φ, i, j, hij, hi, hj⟩
      · obtain ⟨eR⟩ := hnonempty
        have hTR : IsTFineRing (Matrix (Fin 2) (Fin 2) R) :=
          (RingEquiv.isTFineRing_iff eR.mapMatrix).mp isTFineRing_matrix_two_zmod_two
        exact (isTFineRing_iff.mp hTR).2 A hA
      · have ih_elem : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
            (∃ t : Fin m, B t t ≠ 0) → IsTFineElement B := fun m hm_pos hm_lt B ⟨t, ht⟩ ↦
          (isTFineRing_iff.mp (ih m hm_lt hm_pos)).2 B fun hB0 ↦ ht (by simp [hB0])
        exact (RingEquiv.isTFineElement_iff φ).mp
          (isTFineElement_of_diag_split hchar {r | r ≠ 0} ih_elem hij hi hj)

/-- Over any locally finite field $F$ and positive integer $n$, the full matrix ring
$\mathbb{M}_n(F)$ is a $t$-fine ring. -/
theorem IsLocallyFiniteField.isTFineRing_matrix (F : Type*) [Field F] [IsLocallyFiniteField F]
    {n : ℕ} (hn : 0 < n) : IsTFineRing (Matrix (Fin n) (Fin n) F) := by
  have : IsTFineRing F := isLocallyFiniteField_iff_isTFineRing.mp inferInstance
  exact IsTFineRing.matrix hn

end UnconditionalFineAndTFineMatrix

end Papers.arxiv_2609_19882
