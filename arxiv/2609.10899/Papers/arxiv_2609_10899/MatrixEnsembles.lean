module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Quantitative universality for
   products of i.i.d. random matrices", arXiv:2609.10899, https://arxiv.org/abs/2609.10899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.DiscreteRandomMatrix.FiniteLocalRing
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import PaperLib.Probability.ProbabilityMassFunction.TotalVariation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Matrix Ensembles, Right-Invariant Statistics, Telescoping Products, and Flags

This module builds the matrix-product, telescoping-tuple, and quotient-flag infrastructure for
`arXiv:2609.10899` on top of the canonical matrix ensembles
(`ProbabilityTheory.iidMatrixPMF`, `ProbabilityTheory.uniformMatrixPMF`,
`ProbabilityTheory.haarSubgroupPMF`, `ProbabilityTheory.haarElementaryPMF`,
`ProbabilityTheory.haarSLPMF`) and product distributions (`ProbabilityTheory.prodPMF`).

## Main declarations

* `Papers.arxiv_2609_10899.IsRightSLInvariant`, `Papers.arxiv_2609_10899.IsRightGLInvariant`:
  predicates for matrix functions invariant under right multiplication by `SL_n(R)` and `GL_n(R)`.
* `Papers.arxiv_2609_10899.colSpan`, `Papers.arxiv_2609_10899.CokernelMod`,
  `Papers.arxiv_2609_10899.CokernelIsoClass`, `Papers.arxiv_2609_10899.cokernelIsoClass`:
  column span, concrete cokernel quotient `R^m ⧸ im(M)`, and `R`-module isomorphism class of the
  cokernel, with right-`GL_n(R)`-invariance and determinant right-`SL_n(R)`-invariance.
* `Papers.arxiv_2609_10899.partialProd`, `Papers.arxiv_2609_10899.colSpan_partialProd_anti`,
  `Papers.arxiv_2609_10899.cokernelPartialProdTransition`: partial products of square matrix
  tuples, the decreasing flag of column spans, and the surjective projective system of cokernels.
* `Papers.arxiv_2609_10899.telescopingTuple`,
  `Papers.arxiv_2609_10899.partialProd_telescopingTuple`,
  `Papers.arxiv_2609_10899.telescopingTuplePMF`: telescoping matrix tuples
  `(M_1 G_1, G_1⁻¹ M_2 G_2, ..., G_{k-1}⁻¹ M_k G_k)` cancelling interior Haar factors in partial
  products.
* `Papers.arxiv_2609_10899.RectTuple`, `Papers.arxiv_2609_10899.rectPartialProd`,
  `Papers.arxiv_2609_10899.rectTelescopingTuple`: composable rectangular matrix tuples, partial
  products, decreasing column-span flags, and telescoping tuples.

## Source correspondence

* Section 1.2 & Remark 1.2.1 (`RandomMatrixProducts-FinalDraft.tex`, lines 77–120): ensembles
  `ℳ`, `𝒰`, `𝒢`, right-invariant statistics (`coker`, `span`, `det`), and flags.
* Section 2.2 & Remark (lines 394–418), Section 2.3 & Remarks (lines 436–554), Section 2.4
  (lines 592–611): right-`SL_n(R)`-invariance, telescoping tuples, and partial-product flags.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10899

open scoped BigOperators ENNReal MatrixGroups
open ProbabilityTheory

section RightInvariants

variable {R : Type*} {α : Type*}

/-- Predicate asserting that `f : Matrix (Fin m) (Fin n) R → α` is invariant under the right
action of `SL_n(R)`. -/
def IsRightSLInvariant [CommRing R] {m n : ℕ} (f : Matrix (Fin m) (Fin n) R → α) : Prop :=
  ∀ (M : Matrix (Fin m) (Fin n) R) (g : Matrix.SpecialLinearGroup (Fin n) R),
    f (M * (g : Matrix (Fin n) (Fin n) R)) = f M

/-- Definitional unfolding of `IsRightSLInvariant`. -/
lemma isRightSLInvariant_def [CommRing R] {m n : ℕ} (f : Matrix (Fin m) (Fin n) R → α) :
    IsRightSLInvariant f =
      (∀ (M : Matrix (Fin m) (Fin n) R) (g : Matrix.SpecialLinearGroup (Fin n) R),
        f (M * (g : Matrix (Fin n) (Fin n) R)) = f M) := by
  unfold IsRightSLInvariant
  rfl

/-- Unfolding `IsRightSLInvariant` as an equivalence. -/
@[simp, grind =]
lemma isRightSLInvariant_iff [CommRing R] {m n : ℕ} (f : Matrix (Fin m) (Fin n) R → α) :
    IsRightSLInvariant f ↔
      ∀ (M : Matrix (Fin m) (Fin n) R) (g : Matrix.SpecialLinearGroup (Fin n) R),
        f (M * (g : Matrix (Fin n) (Fin n) R)) = f M := by
  rw [isRightSLInvariant_def]

/-- Predicate asserting that `f : Matrix (Fin m) (Fin n) R → α` is invariant under the right
action of `GL_n(R)`. -/
def IsRightGLInvariant [Ring R] {m n : ℕ} (f : Matrix (Fin m) (Fin n) R → α) : Prop :=
  ∀ (M : Matrix (Fin m) (Fin n) R) (g : GL (Fin n) R),
    f (M * (g : Matrix (Fin n) (Fin n) R)) = f M

/-- Definitional unfolding of `IsRightGLInvariant`. -/
lemma isRightGLInvariant_def [Ring R] {m n : ℕ} (f : Matrix (Fin m) (Fin n) R → α) :
    IsRightGLInvariant f =
      (∀ (M : Matrix (Fin m) (Fin n) R) (g : GL (Fin n) R),
        f (M * (g : Matrix (Fin n) (Fin n) R)) = f M) := by
  unfold IsRightGLInvariant
  rfl

/-- Unfolding `IsRightGLInvariant` as an equivalence. -/
@[simp, grind =]
lemma isRightGLInvariant_iff [Ring R] {m n : ℕ} (f : Matrix (Fin m) (Fin n) R → α) :
    IsRightGLInvariant f ↔
      ∀ (M : Matrix (Fin m) (Fin n) R) (g : GL (Fin n) R),
        f (M * (g : Matrix (Fin n) (Fin n) R)) = f M := by
  rw [isRightGLInvariant_def]

/-- Every right-`GL_n(R)`-invariant function is right-`SL_n(R)`-invariant. -/
theorem IsRightGLInvariant.isRightSLInvariant [CommRing R] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) R → α} (hf : IsRightGLInvariant f) :
    IsRightSLInvariant f := by
  rw [isRightGLInvariant_def] at hf
  rw [isRightSLInvariant_def]
  exact fun M g => hf M g.toGL

/-- Right-`GL_n(R)`-invariance is preserved under post-composition. -/
theorem IsRightGLInvariant.comp [Ring R] {m n : ℕ} {β : Type*}
    {f : Matrix (Fin m) (Fin n) R → α} (hf : IsRightGLInvariant f) (h : α → β) :
    IsRightGLInvariant (h ∘ f) := by
  rw [isRightGLInvariant_def] at hf ⊢
  exact fun M g => congrArg h (hf M g)

/-- Right-`SL_n(R)`-invariance is preserved under post-composition. -/
theorem IsRightSLInvariant.comp [CommRing R] {m n : ℕ} {β : Type*}
    {f : Matrix (Fin m) (Fin n) R → α} (hf : IsRightSLInvariant f) (h : α → β) :
    IsRightSLInvariant (h ∘ f) := by
  rw [isRightSLInvariant_def] at hf ⊢
  exact fun M g => congrArg h (hf M g)

/-- The column span `im(M) ≤ R^m` of an `m × n` matrix `M` over a commutative ring `R`. -/
def colSpan [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    Submodule R (Fin m → R) :=
  LinearMap.range (Matrix.mulVecLin M)

/-- Definitional unfolding of `colSpan`. -/
lemma colSpan_def [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    colSpan M = LinearMap.range (Matrix.mulVecLin M) := by
  unfold colSpan
  rfl

/-- Right multiplication by any invertible matrix `g : GL_n(R)` preserves the column span of `M`. -/
theorem colSpan_mul_gl [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (g : GL (Fin n) R) :
    colSpan (M * (g : Matrix (Fin n) (Fin n) R)) = colSpan M := by
  ext v
  simp only [colSpan_def, LinearMap.mem_range, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨g.val.mulVec w, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(g⁻¹ : GL (Fin n) R).val.mulVec w, ?_⟩
    rw [Matrix.mulVec_mulVec]
    simp

/-- Column span is right-`GL_n(R)`-invariant (and hence right-`SL_n(R)`-invariant). -/
theorem colSpan_isRightGLInvariant [CommRing R] (m n : ℕ) :
    IsRightGLInvariant (colSpan : Matrix (Fin m) (Fin n) R → Submodule R (Fin m → R)) := by
  rw [isRightGLInvariant_def]
  exact fun M g => colSpan_mul_gl M g

/-- The cokernel module `R^m ⧸ im(M)` of an `m × n` matrix `M` over a commutative ring `R`. -/
abbrev CokernelMod [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : Type _ :=
  (Fin m → R) ⧸ colSpan M

/-- Right multiplication by `g : GL_n(R)` leaves the cokernel module `R^m ⧸ im(M)` unchanged. -/
theorem cokernelMod_mul_gl [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (g : GL (Fin n) R) :
    CokernelMod (M * (g : Matrix (Fin n) (Fin n) R)) = CokernelMod M := by
  dsimp only [CokernelMod]
  rw [colSpan_mul_gl]

/-- Concrete cokernel module is right-`GL_n(R)`-invariant (and hence right-`SL_n(R)`-invariant). -/
theorem cokernelMod_isRightGLInvariant [CommRing R] (m n : ℕ) :
    IsRightGLInvariant (CokernelMod : Matrix (Fin m) (Fin n) R → Type _) := by
  rw [isRightGLInvariant_def]
  exact fun M g => cokernelMod_mul_gl M g

/-- Definitional unfolding of `CokernelMod`. -/
lemma cokernelMod_def [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    CokernelMod M = ((Fin m → R) ⧸ colSpan M) :=
  rfl

/-- If the column span of `M` is `⊤`, then `CokernelMod M` is a subsingleton. -/
theorem cokernelMod_subsingleton_of_colSpan_eq_top [CommRing R] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) R} (htop : colSpan M = ⊤) :
    Subsingleton (CokernelMod M) := by
  rw [cokernelMod_def, htop]
  infer_instance

/-- Canonical `R`-linear equivalence `CokernelMod 0 ≃ₗ[R] (Fin m → R)` for the zero matrix. -/
noncomputable def cokernelModZeroEquiv (R : Type*) [CommRing R] (m n : ℕ) :
    CokernelMod (0 : Matrix (Fin m) (Fin n) R) ≃ₗ[R] (Fin m → R) := by
  have hbot : colSpan (0 : Matrix (Fin m) (Fin n) R) = ⊥ := by
    ext v
    simp [colSpan_def]
  exact Submodule.quotEquivOfEqBot _ hbot

/-- Over a finite commutative ring `R`, the cokernel of the zero `m × n` matrix has cardinality
`(Fintype.card R) ^ m`. -/
theorem cokernelMod_zero_card (R : Type*) [CommRing R] [Fintype R] (m n : ℕ) :
    @Fintype.card (CokernelMod (0 : Matrix (Fin m) (Fin n) R))
      (Fintype.ofEquiv (Fin m → R) (cokernelModZeroEquiv R m n).symm.toEquiv) =
      (Fintype.card R) ^ m := by
  let _ : Fintype (CokernelMod (0 : Matrix (Fin m) (Fin n) R)) :=
    Fintype.ofEquiv (Fin m → R) (cokernelModZeroEquiv R m n).symm.toEquiv
  rw [Fintype.card_congr (cokernelModZeroEquiv R m n).toEquiv, Fintype.card_fun, Fintype.card_fin]

/-- Setoid on submodules of `R^m` identifying quotients `R^m ⧸ S₁` and `R^m ⧸ S₂` that are
`R`-linearly isomorphic. -/
@[expose] def cokernelQuotientSetoid (R : Type*) [CommRing R] (m : ℕ) :
    Setoid (Submodule R (Fin m → R)) where
  r S₁ S₂ := Nonempty (((Fin m → R) ⧸ S₁) ≃ₗ[R] ((Fin m → R) ⧸ S₂))
  iseqv :=
    ⟨fun _ => ⟨LinearEquiv.refl R _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of cokernel `R`-modules of `m`-row matrices over `R`. -/
@[expose] def CokernelIsoClass (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  Quotient (cokernelQuotientSetoid R m)

instance instFiniteCokernelIsoClass {R : Type*} [CommRing R] [Finite R] (m : ℕ) :
    Finite (CokernelIsoClass R m) := by
  have _ : Finite (Submodule R (Fin m → R)) :=
    Finite.of_injective (fun S : Submodule R (Fin m → R) => (S : Set (Fin m → R)))
      SetLike.coe_injective
  exact Quotient.finite _

/-- The `R`-module isomorphism class `[coker(M)]` of an `m × n` matrix `M`. -/
def cokernelIsoClass [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    CokernelIsoClass R m :=
  Quotient.mk (cokernelQuotientSetoid R m) (colSpan M)

/-- Definitional unfolding of `cokernelIsoClass`. -/
lemma cokernelIsoClass_def [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    cokernelIsoClass M = Quotient.mk (cokernelQuotientSetoid R m) (colSpan M) := by
  unfold cokernelIsoClass
  rfl

/-- Two matrices have the same `cokernelIsoClass` if and only if their cokernel `R`-modules are
linearly isomorphic. -/
theorem cokernelIsoClass_eq_iff [CommRing R] {m n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin m) (Fin n₁) R) (M₂ : Matrix (Fin m) (Fin n₂) R) :
    cokernelIsoClass M₁ = cokernelIsoClass M₂ ↔
      Nonempty (CokernelMod M₁ ≃ₗ[R] CokernelMod M₂) := by
  rw [cokernelIsoClass_def, cokernelIsoClass_def]
  exact Quotient.eq (r := cokernelQuotientSetoid R m)

/-- Cokernel isomorphism class is right-`GL_n(R)`-invariant (and hence right-`SL_n(R)`-invariant).
-/
theorem cokernelIsoClass_isRightGLInvariant [CommRing R] (m n : ℕ) :
    IsRightGLInvariant (cokernelIsoClass : Matrix (Fin m) (Fin n) R → CokernelIsoClass R m) := by
  rw [isRightGLInvariant_def]
  intro M g
  rw [cokernelIsoClass_def, cokernelIsoClass_def, colSpan_mul_gl]

/-- Determinant is right-`SL_n(R)`-invariant on square `n × n` matrices. -/
theorem det_isRightSLInvariant [CommRing R] (n : ℕ) :
    IsRightSLInvariant (Matrix.det : Matrix (Fin n) (Fin n) R → R) := by
  rw [isRightSLInvariant_def]
  intro M g
  simp [Matrix.det_mul]

end RightInvariants

section SquareProductsAndFlags

variable {R : Type*}

/-- The partial product `Ms 0 * Ms 1 * ⋯ * Ms j` of a `k`-tuple of `N × N` matrices. -/
def partialProd [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) (j : Fin k) :
    Matrix (Fin N) (Fin N) R :=
  (List.ofFn fun i : Fin (j.1 + 1) => Ms ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩).prod

/-- Definitional unfolding of `partialProd`. -/
lemma partialProd_def [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) (j : Fin k) :
    partialProd Ms j =
      (List.ofFn fun i : Fin (j.1 + 1) => Ms ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩).prod := by
  unfold partialProd
  rfl

/-- The initial partial product `partialProd Ms 0` equals `Ms 0`. -/
@[simp]
theorem partialProd_zero [Ring R] {k N : ℕ} [NeZero k]
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) :
    partialProd Ms 0 = Ms 0 := by
  rw [partialProd_def, List.ofFn_succ]
  simp

/-- Step relation `partialProd Ms (j + 1) = partialProd Ms j * Ms (j + 1)`. -/
theorem partialProd_succ [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) (j : ℕ) (hj : j + 1 < k) :
    partialProd Ms ⟨j + 1, hj⟩ =
      partialProd Ms ⟨j, Nat.lt_of_succ_lt hj⟩ * Ms ⟨j + 1, hj⟩ := by
  rw [partialProd_def, partialProd_def, List.ofFn_succ', List.prod_concat]
  rfl

/-- The final partial product `partialProd Ms (Fin.last k)` equals `(List.ofFn Ms).prod`. -/
theorem partialProd_last_eq_listProd [Ring R] {k N : ℕ}
    (Ms : Fin (k + 1) → Matrix (Fin N) (Fin N) R) :
    partialProd Ms (Fin.last k) = (List.ofFn Ms).prod := by
  rw [partialProd_def]
  congr 1

/-- Partial products of a `Fin.snoc` extension preserve all earlier partial products and append the
final matrix on the right. -/
theorem partialProd_snoc_castSucc [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) (M : Matrix (Fin N) (Fin N) R) (j : Fin k) :
    partialProd (Fin.snoc Ms M) j.castSucc = partialProd Ms j := by
  rw [partialProd_def, partialProd_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, Fin.snoc]
    have hlt : i < k := Nat.lt_of_lt_of_le hi1 j.2
    simp [hlt]

/-- The final partial product of `Fin.snoc Ms M` equals `(List.ofFn Ms).prod * M`. -/
theorem partialProd_snoc_last [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) (M : Matrix (Fin N) (Fin N) R) :
    partialProd (Fin.snoc Ms M) (Fin.last k) = (List.ofFn Ms).prod * M := by
  rw [partialProd_last_eq_listProd, List.ofFn_succ', List.prod_concat]
  congr 1
  · congr 1
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_ofFn] at hi
      simp [Fin.snoc]
  · simp [Fin.snoc]

/-- The sequence of column spans `im(M_1 ⋯ M_j)` of partial products of square matrices is
antitone (a decreasing flag of submodules `im(M_1) ≥ im(M_1 M_2) ≥ ⋯`). -/
theorem colSpan_partialProd_anti [CommRing R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) :
    Antitone fun j : Fin k => colSpan (partialProd Ms j) := by
  intro i j hij
  dsimp only
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  change iv ≤ jv at hij
  have hdiff : ∀ (d : ℕ) (hd : iv + d < k),
      colSpan (partialProd Ms ⟨iv + d, hd⟩) ≤ colSpan (partialProd Ms ⟨iv, hi⟩) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
        intro hd
        have hd' : iv + d < k := Nat.lt_of_succ_lt hd
        have hstep : colSpan (partialProd Ms ⟨iv + d + 1, hd⟩) ≤
            colSpan (partialProd Ms ⟨iv + d, hd'⟩) := by
          rw [partialProd_succ]
          rintro v ⟨w, rfl⟩
          simp only [colSpan_def, LinearMap.mem_range, Matrix.mulVecLin_apply,
            ← Matrix.mulVec_mulVec]
          exact ⟨_, rfl⟩
        exact hstep.trans (ih hd')
  have heq : (⟨jv, hj⟩ : Fin k) = ⟨iv + (jv - iv), by omega⟩ := by
    ext; simp; omega
  rw [heq]
  exact hdiff (jv - iv) (by omega)

/-- The nested flag of column spans `i ↦ colSpan (partialProd Ms i)` wrapped as an antitone
sequence of submodules of `R^N`. -/
def colSpanFlag [CommRing R] {k N : ℕ} (Ms : Fin k → Matrix (Fin N) (Fin N) R) :
    { S : Fin k → Submodule R (Fin N → R) // Antitone S } :=
  ⟨fun j => colSpan (partialProd Ms j), colSpan_partialProd_anti Ms⟩

/-- Two matrix tuples have equal `colSpanFlag` iff their column spans match at every index. -/
theorem colSpanFlag_eq_iff [CommRing R] {k N : ℕ}
    (Ms₁ Ms₂ : Fin k → Matrix (Fin N) (Fin N) R) :
    colSpanFlag Ms₁ = colSpanFlag Ms₂ ↔
      ∀ j : Fin k, colSpan (partialProd Ms₁ j) = colSpan (partialProd Ms₂ j) := by
  unfold colSpanFlag
  simp [Subtype.ext_iff, funext_iff]

/-- The canonical quotient epimorphism `coker(M_1 ⋯ M_j) →ₗ[R] coker(M_1 ⋯ M_i)` for `i ≤ j`,
realizing Remark 2.3.2's flag of cokernels `coker(M_1) ← coker(M_1 M_2) ← ⋯`. -/
noncomputable def cokernelPartialProdTransition [CommRing R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) {i j : Fin k} (hij : i ≤ j) :
    CokernelMod (partialProd Ms j) →ₗ[R] CokernelMod (partialProd Ms i) :=
  Submodule.factor (colSpan_partialProd_anti Ms hij)

/-- The cokernel transition map `cokernelPartialProdTransition` is surjective for every `i ≤ j`. -/
theorem cokernelPartialProdTransition_surjective [CommRing R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) {i j : Fin k} (hij : i ≤ j) :
    Function.Surjective (cokernelPartialProdTransition Ms hij) := by
  unfold cokernelPartialProdTransition
  exact Submodule.factor_surjective _

/-- Coherent projective-system composition law for `cokernelPartialProdTransition`. -/
theorem cokernelPartialProdTransition_comp [CommRing R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) {i j l : Fin k} (hij : i ≤ j) (hjl : j ≤ l) :
    (cokernelPartialProdTransition Ms hij).comp (cokernelPartialProdTransition Ms hjl) =
      cokernelPartialProdTransition Ms (hij.trans hjl) := by
  unfold cokernelPartialProdTransition
  exact Submodule.factor_comp _ _

/-- The telescoping `k`-tuple `(M_0 G_0, G_0⁻¹ M_1 G_1, ..., G_{k-2}⁻¹ M_{k-1} G_{k-1})` of
square matrices over `R` associated with `Ms : Fin k → Mat` and `Gs : Fin k → GL_N(R)`. -/
def telescopingTuple [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R)
    (Gs : Fin k → GL (Fin N) R) (i : Fin k) :
    Matrix (Fin N) (Fin N) R :=
  if i.1 = 0 then
    Ms i * (Gs i : Matrix (Fin N) (Fin N) R)
  else
    ((Gs ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)⁻¹ : GL (Fin N) R).val *
      Ms i * (Gs i : Matrix (Fin N) (Fin N) R)

/-- Evaluation of `telescopingTuple` at index `0`. -/
@[simp]
theorem telescopingTuple_zero [Ring R] {k N : ℕ} [NeZero k]
    (Ms : Fin k → Matrix (Fin N) (Fin N) R)
    (Gs : Fin k → GL (Fin N) R) :
    telescopingTuple Ms Gs 0 = Ms 0 * (Gs 0 : Matrix (Fin N) (Fin N) R) := by
  unfold telescopingTuple
  simp

/-- Evaluation of `telescopingTuple` at a successor index `⟨j + 1, hj⟩`. -/
@[simp]
theorem telescopingTuple_succ [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R)
    (Gs : Fin k → GL (Fin N) R) (j : ℕ) (hj : j + 1 < k) :
    telescopingTuple Ms Gs ⟨j + 1, hj⟩ =
      ((Gs ⟨j, Nat.lt_of_succ_lt hj⟩)⁻¹ : GL (Fin N) R).val *
        Ms ⟨j + 1, hj⟩ * (Gs ⟨j + 1, hj⟩ : Matrix (Fin N) (Fin N) R) := by
  unfold telescopingTuple
  simp

/-- Every partial product of `telescopingTuple Ms Gs` cancels interior Haar factors, leaving
`partialProd Ms j * Gs j`. -/
theorem partialProd_telescopingTuple [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R)
    (Gs : Fin k → GL (Fin N) R) (j : Fin k) :
    partialProd (telescopingTuple Ms Gs) j =
      partialProd Ms j * (Gs j : Matrix (Fin N) (Fin N) R) := by
  rcases j with ⟨jv, hj⟩
  induction jv with
  | zero =>
      have hk : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)⟩
      change partialProd (telescopingTuple Ms Gs) 0 =
        partialProd Ms 0 * (Gs 0 : Matrix (Fin N) (Fin N) R)
      simp
  | succ t ih =>
      have ht : t < k := Nat.lt_of_succ_lt hj
      have hih := ih ht
      rw [partialProd_succ _ t hj, partialProd_succ Ms t hj, hih, telescopingTuple_succ]
      calc
        partialProd Ms ⟨t, ht⟩ * (Gs ⟨t, ht⟩ : Matrix (Fin N) (Fin N) R) *
            (((Gs ⟨t, ht⟩)⁻¹ : GL (Fin N) R).val * Ms ⟨t + 1, hj⟩ *
              (Gs ⟨t + 1, hj⟩ : Matrix (Fin N) (Fin N) R))
          = partialProd Ms ⟨t, ht⟩ *
              ((Gs ⟨t, ht⟩ : Matrix (Fin N) (Fin N) R) *
                ((Gs ⟨t, ht⟩)⁻¹ : GL (Fin N) R).val) *
              Ms ⟨t + 1, hj⟩ * (Gs ⟨t + 1, hj⟩ : Matrix (Fin N) (Fin N) R) := by
              simp only [Matrix.mul_assoc]
        _ = partialProd Ms ⟨t, ht⟩ * Ms ⟨t + 1, hj⟩ *
              (Gs ⟨t + 1, hj⟩ : Matrix (Fin N) (Fin N) R) := by
              simp

/-- Extending `Ms` and `Gs` by `Fin.snoc` extends `telescopingTuple` by appending
`gprev⁻¹ * M_last * G_last`, where `gprev` is the last element of `Gs` (or `1` when `k = 0`). -/
theorem telescopingTuple_snoc [Ring R] {k N : ℕ}
    (Ms : Fin k → Matrix (Fin N) (Fin N) R) (M_last : Matrix (Fin N) (Fin N) R)
    (Gs : Fin k → GL (Fin N) R) (G_last : GL (Fin N) R) :
    telescopingTuple (Fin.snoc Ms M_last) (Fin.snoc Gs G_last) =
      Fin.snoc (telescopingTuple Ms Gs)
        (((if hk : 0 < k then Gs ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ else 1)⁻¹ :
            GL (Fin N) R).val * M_last * (G_last : Matrix (Fin N) (Fin N) R)) := by
  ext i r c
  refine congrFun (congrFun ?_ r) c
  by_cases hilast : i.1 < k
  · have hi_eq : i = (⟨i.1, hilast⟩ : Fin k).castSucc := rfl
    rw [hi_eq, Fin.snoc_castSucc]
    unfold telescopingTuple
    by_cases h0 : i.1 = 0
    · simp only [Fin.val_castSucc, h0, ↓reduceIte, Fin.snoc_castSucc]
      rfl
    · simp only [Fin.val_castSucc, h0, ↓reduceIte, Fin.snoc_castSucc]
      have hprev : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin (k + 1)) =
          (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hilast⟩ : Fin k).castSucc := rfl
      rw [hprev, Fin.snoc_castSucc]
  · have hik : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hik, Fin.snoc_last]
    unfold telescopingTuple
    cases k with
    | zero =>
        simp [Fin.snoc]
        rfl
    | succ m =>
        simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.zero_lt_succ, ↓reduceDIte, Fin.snoc_last]
        have hprev : (⟨m + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Fin.last _).2⟩ :
            Fin (m + 2)) = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc := rfl
        rw [hprev, Fin.snoc_castSucc]
        rfl

/-- Product of `k` independent `N × N` i.i.d. random matrices with entry law `ξ`. -/
noncomputable def iidMatrixTuplePMF {R : Type*} [Finite R]
    (k N : ℕ) (ξ : PMF R) : PMF (Fin k → Matrix (Fin N) (Fin N) R) :=
  let _ : Fintype R := Fintype.ofFinite R
  prodPMF fun _ : Fin k => iidMatrixPMF N N ξ

/-- Definitional unfolding of `iidMatrixTuplePMF`. -/
lemma iidMatrixTuplePMF_def {R : Type*} [Fintype R] (k N : ℕ) (ξ : PMF R) :
    iidMatrixTuplePMF k N ξ = prodPMF fun _ : Fin k => iidMatrixPMF N N ξ := by
  unfold iidMatrixTuplePMF
  convert rfl

/-- Product of `k` independent `N × N` uniform random matrices over `R`. -/
noncomputable def uniformMatrixTuplePMF (R : Type*) [Finite R] [Nonempty R]
    (k N : ℕ) : PMF (Fin k → Matrix (Fin N) (Fin N) R) :=
  let _ : Fintype R := Fintype.ofFinite R
  prodPMF fun _ : Fin k => uniformMatrixPMF N N R

/-- Definitional unfolding of `uniformMatrixTuplePMF`. -/
lemma uniformMatrixTuplePMF_def (R : Type*) [Fintype R] [Nonempty R] (k N : ℕ) :
    uniformMatrixTuplePMF R k N = prodPMF fun _ : Fin k => uniformMatrixPMF N N R := by
  unfold uniformMatrixTuplePMF
  convert rfl

/-- Distribution of the matrix product `M_1 ⋯ M_k` of `k` independent i.i.d. `N × N` matrices. -/
noncomputable def iidMatrixProdPMF {R : Type*} [Ring R] [Finite R]
    (k N : ℕ) (ξ : PMF R) : PMF (Matrix (Fin N) (Fin N) R) :=
  (iidMatrixTuplePMF k N ξ).map fun Ms => (List.ofFn Ms).prod

/-- Definitional unfolding of `iidMatrixProdPMF`. -/
lemma iidMatrixProdPMF_def {R : Type*} [Ring R] [Finite R] (k N : ℕ) (ξ : PMF R) :
    iidMatrixProdPMF k N ξ = (iidMatrixTuplePMF k N ξ).map fun Ms => (List.ofFn Ms).prod := by
  unfold iidMatrixProdPMF
  rfl

/-- Distribution of the matrix product `U_1 ⋯ U_k` of `k` independent uniform `N × N` matrices. -/
noncomputable def uniformMatrixProdPMF (R : Type*) [Ring R] [Finite R] [Nonempty R]
    (k N : ℕ) : PMF (Matrix (Fin N) (Fin N) R) :=
  (uniformMatrixTuplePMF R k N).map fun Us => (List.ofFn Us).prod

/-- Definitional unfolding of `uniformMatrixProdPMF`. -/
lemma uniformMatrixProdPMF_def (R : Type*) [Ring R] [Finite R] [Nonempty R] (k N : ℕ) :
    uniformMatrixProdPMF R k N =
      (uniformMatrixTuplePMF R k N).map fun Us => (List.ofFn Us).prod := by
  unfold uniformMatrixProdPMF
  rfl

/-- Distribution of the telescoping `k`-tuple
`(M_0 G_0, G_0⁻¹ M_1 G_1, ..., G_{k-2}⁻¹ M_{k-1} G_{k-1})` when `(M_i)` are i.i.d. and `(G_i)` are
independent Haar on `H ≤ GL_N(R)`. -/
noncomputable def telescopingTuplePMF {R : Type*} [Ring R] [Finite R]
    (k N : ℕ) (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) :
    PMF (Fin k → Matrix (Fin N) (Fin N) R) :=
  let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite _
  (iidMatrixTuplePMF k N ξ).bind fun Ms =>
    (prodPMF fun _ : Fin k => haarSubgroupPMF H).map fun Gs =>
      telescopingTuple Ms Gs

/-- Definitional unfolding of `telescopingTuplePMF`. -/
lemma telescopingTuplePMF_def {R : Type*} [Ring R] [Finite R]
    (k N : ℕ) (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) :
    telescopingTuplePMF k N H ξ =
      let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite _
      (iidMatrixTuplePMF k N ξ).bind fun Ms =>
        (prodPMF fun _ : Fin k => haarSubgroupPMF H).map fun Gs =>
          telescopingTuple Ms Gs := by
  unfold telescopingTuplePMF
  rfl

/-- Pushforward of any tuple statistic `j ↦ f (partialProd Ms j)` along `telescopingTuplePMF`
agrees with pushing forward `iidMatrixTuplePMF` whenever `f` is right-`SL_N(R)`-invariant and
`H ≤ SL_N(R)`. -/
theorem telescopingTuplePMF_map_partialProd_eq
    {R : Type*} [CommRing R] [Finite R] {α : Type*}
    (k N : ℕ) (H : Subgroup (GL (Fin N) R)) (hH : H ≤ Matrix.specialLinearSubgroup N R)
    (ξ : PMF R) (f : Matrix (Fin N) (Fin N) R → α) (hf : IsRightSLInvariant f) :
    (telescopingTuplePMF k N H ξ).map (fun Xs j => f (partialProd Xs j)) =
      (iidMatrixTuplePMF k N ξ).map (fun Ms j => f (partialProd Ms j)) := by
  classical
  let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite _
  rw [telescopingTuplePMF_def, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (iidMatrixTuplePMF k N ξ), PMF.map_bind]
  refine congrArg (PMF.bind (iidMatrixTuplePMF k N ξ)) (funext fun Ms => ?_)
  rw [PMF.map_comp, PMF.pure_map]
  have hconst : ∀ Gs ∈ (prodPMF fun _ : Fin k => haarSubgroupPMF H).support,
      (fun j => f (partialProd (telescopingTuple Ms Gs) j)) = fun j => f (partialProd Ms j) := by
    intro Gs hGs
    ext j
    rw [partialProd_telescopingTuple]
    have hj_supp : Gs j ∈ (haarSubgroupPMF H).support := by
      rw [← map_eval_prodPMF (fun _ : Fin k => haarSubgroupPMF H) j, PMF.support_map]
      exact ⟨Gs, hGs, rfl⟩
    have hj_mem : Gs j ∈ Matrix.specialLinearSubgroup N R := by
      apply hH
      simpa [support_haarSubgroupPMF] using hj_supp
    obtain ⟨s, hs⟩ := (Matrix.specialLinearSubgroup_def N R ▸ hj_mem)
    have hmat : (Gs j : Matrix (Fin N) (Fin N) R) = (s : Matrix (Fin N) (Fin N) R) := by
      rw [← hs]
      rfl
    rw [hmat]
    rw [isRightSLInvariant_def] at hf
    exact hf (partialProd Ms j) s
  ext y
  rw [PMF.map_apply]
  trans (∑' Gs : Fin k → GL (Fin N) R,
      if y = fun j => f (partialProd Ms j)
      then (prodPMF fun _ : Fin k => haarSubgroupPMF H) Gs else 0)
  · refine tsum_congr fun Gs => ?_
    dsimp only [Function.comp_def]
    by_cases hmem : Gs ∈ (prodPMF fun _ : Fin k => haarSubgroupPMF H).support
    · simp only [hconst Gs hmem]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  · by_cases hy : y = fun j => f (partialProd Ms j)
    · simp only [hy, ↓reduceIte, PMF.pure_apply_self]
      exact PMF.tsum_coe _
    · simp [hy]

end SquareProductsAndFlags

section RectangularProductsAndFlags

variable {R : Type*}

/-- Type of composable `k`-tuples of rectangular matrices with row/column profile
`dims : Fin (k + 1) → ℕ`. -/
abbrev RectTuple (R : Type*) {k : ℕ} (dims : Fin (k + 1) → ℕ) : Type _ :=
  ∀ i : Fin k,
    Matrix (Fin (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R

/-- Type of `k`-tuples of invertible matrices `GL (Fin (dims ⟨i.1 + 1, ...⟩)) R` matching the
column dimensions of a `RectTuple R dims`. -/
abbrev RectGroupTuple (R : Type*) [Ring R] {k : ℕ} (dims : Fin (k + 1) → ℕ) : Type _ :=
  ∀ i : Fin k, GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R

/-- Recursive partial product `Ms 0 * ⋯ * Ms j` of a composable rectangular matrix tuple. -/
def rectPartialProdAux [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) :
    (j : ℕ) → (hj : j < k) →
      Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
        (Fin (dims ⟨j + 1, Nat.succ_lt_succ hj⟩)) R
  | 0, hj => Ms ⟨0, hj⟩
  | j + 1, hj => rectPartialProdAux Ms j (Nat.lt_of_succ_lt hj) * Ms ⟨j + 1, hj⟩

/-- Partial product `Ms 0 * ⋯ * Ms j` of a composable rectangular tuple `Ms : RectTuple R dims`,
producing a `dims 0 × dims (j + 1)` matrix. -/
def rectPartialProd [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (j : Fin k) :
    Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R :=
  rectPartialProdAux Ms j.1 j.2

/-- Initial rectangular partial product at `j = ⟨0, hj⟩` equals `Ms ⟨0, hj⟩`. -/
@[simp]
theorem rectPartialProd_zero [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (hj : 0 < k) :
    rectPartialProd Ms ⟨0, hj⟩ = Ms ⟨0, hj⟩ := by
  unfold rectPartialProd rectPartialProdAux
  rfl

/-- Step identity for `rectPartialProd`. -/
theorem rectPartialProd_succ [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (j : ℕ) (hj : j + 1 < k) :
    rectPartialProd Ms ⟨j + 1, hj⟩ =
      rectPartialProd Ms ⟨j, Nat.lt_of_succ_lt hj⟩ * Ms ⟨j + 1, hj⟩ := by
  unfold rectPartialProd
  rfl

/-- The sequence of column spans `im(M_1 ⋯ M_j) ≤ R^(dims 0)` of rectangular partial products is
antitone (`im(M_1) ≥ im(M_1 M_2) ≥ ⋯`). -/
theorem colSpan_rectPartialProd_anti [CommRing R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) :
    Antitone fun j : Fin k => colSpan (rectPartialProd Ms j) := by
  intro i j hij
  dsimp only
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  change iv ≤ jv at hij
  have hdiff : ∀ (d : ℕ) (hd : iv + d < k),
      colSpan (rectPartialProd Ms ⟨iv + d, hd⟩) ≤ colSpan (rectPartialProd Ms ⟨iv, hi⟩) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
        intro hd
        have hd' : iv + d < k := Nat.lt_of_succ_lt hd
        have hstep : colSpan (rectPartialProd Ms ⟨iv + d + 1, hd⟩) ≤
            colSpan (rectPartialProd Ms ⟨iv + d, hd'⟩) := by
          rw [rectPartialProd_succ]
          rintro v ⟨w, rfl⟩
          simp only [colSpan_def, LinearMap.mem_range, Matrix.mulVecLin_apply,
            ← Matrix.mulVec_mulVec]
          exact ⟨_, rfl⟩
        exact hstep.trans (ih hd')
  have heq : (⟨jv, hj⟩ : Fin k) = ⟨iv + (jv - iv), by omega⟩ := by
    ext; simp; omega
  rw [heq]
  exact hdiff (jv - iv) (by omega)

/-- The canonical quotient epimorphism `coker(M_1 ⋯ M_j) →ₗ[R] coker(M_1 ⋯ M_i)` for composable
rectangular matrices (`i ≤ j`). -/
noncomputable def cokernelRectPartialProdTransition [CommRing R] {k : ℕ}
    {dims : Fin (k + 1) → ℕ} (Ms : RectTuple R dims) {i j : Fin k} (hij : i ≤ j) :
    CokernelMod (rectPartialProd Ms j) →ₗ[R] CokernelMod (rectPartialProd Ms i) :=
  Submodule.factor (colSpan_rectPartialProd_anti Ms hij)

/-- The rectangular cokernel transition map is surjective for every `i ≤ j`. -/
theorem cokernelRectPartialProdTransition_surjective [CommRing R] {k : ℕ}
    {dims : Fin (k + 1) → ℕ} (Ms : RectTuple R dims) {i j : Fin k} (hij : i ≤ j) :
    Function.Surjective (cokernelRectPartialProdTransition Ms hij) := by
  unfold cokernelRectPartialProdTransition
  exact Submodule.factor_surjective _

/-- The telescoping rectangular `k`-tuple `(M_0 G_0, G_0⁻¹ M_1 G_1, ...)`. -/
def rectTelescopingTuple [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (Gs : RectGroupTuple R dims) : RectTuple R dims
  | ⟨0, hi⟩ => Ms ⟨0, hi⟩ * (Gs ⟨0, hi⟩ : Matrix _ _ R)
  | ⟨t + 1, hi⟩ =>
      ((Gs ⟨t, Nat.lt_of_succ_lt hi⟩)⁻¹ : GL _ R).val *
        Ms ⟨t + 1, hi⟩ * (Gs ⟨t + 1, hi⟩ : Matrix _ _ R)

/-- Evaluation of `rectTelescopingTuple` at index `⟨0, hi⟩`. -/
@[simp]
theorem rectTelescopingTuple_zero [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (Gs : RectGroupTuple R dims) (hi : 0 < k) :
    rectTelescopingTuple Ms Gs ⟨0, hi⟩ =
      Ms ⟨0, hi⟩ *
        (Gs ⟨0, hi⟩ : Matrix (Fin (dims ⟨0 + 1, Nat.succ_lt_succ hi⟩))
          (Fin (dims ⟨0 + 1, Nat.succ_lt_succ hi⟩)) R) := by
  unfold rectTelescopingTuple
  rfl

/-- Evaluation of `rectTelescopingTuple` at successor index `⟨t + 1, hi⟩`. -/
@[simp]
theorem rectTelescopingTuple_succ [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (Gs : RectGroupTuple R dims) (t : ℕ) (hi : t + 1 < k) :
    rectTelescopingTuple Ms Gs ⟨t + 1, hi⟩ =
      ((Gs ⟨t, Nat.lt_of_succ_lt hi⟩)⁻¹ :
          GL (Fin (dims ⟨t + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt hi)⟩)) R).val *
        Ms ⟨t + 1, hi⟩ *
        (Gs ⟨t + 1, hi⟩ : Matrix (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hi⟩))
          (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hi⟩)) R) := by
  unfold rectTelescopingTuple
  rfl

/-- Every partial product of `rectTelescopingTuple Ms Gs` cancels interior Haar factors, leaving
`rectPartialProd Ms j * Gs j`. -/
theorem rectPartialProd_telescopingTuple [Ring R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms : RectTuple R dims) (Gs : RectGroupTuple R dims) (j : Fin k) :
    rectPartialProd (rectTelescopingTuple Ms Gs) j =
      rectPartialProd Ms j *
        (Gs j : Matrix (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
          (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R) := by
  rcases j with ⟨jv, hj⟩
  induction jv with
  | zero =>
      unfold rectPartialProd rectPartialProdAux rectTelescopingTuple
      rfl
  | succ t ih =>
      have ht : t < k := Nat.lt_of_succ_lt hj
      have hih := ih ht
      rw [rectPartialProd_succ, rectPartialProd_succ Ms t hj, hih]
      have hstep : rectTelescopingTuple Ms Gs ⟨t + 1, hj⟩ =
          ((Gs ⟨t, ht⟩)⁻¹ : GL (Fin (dims ⟨t + 1, Nat.succ_lt_succ ht⟩)) R).val *
            Ms ⟨t + 1, hj⟩ *
            (Gs ⟨t + 1, hj⟩ : Matrix (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hj⟩))
              (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hj⟩)) R) := rfl
      rw [hstep]
      simp only [Matrix.mul_assoc]
      have hcancel :
          (Gs ⟨t, ht⟩ : Matrix (Fin (dims ⟨t + 1, Nat.succ_lt_succ ht⟩))
            (Fin (dims ⟨t + 1, Nat.succ_lt_succ ht⟩)) R) *
          (((Gs ⟨t, ht⟩)⁻¹ : GL (Fin (dims ⟨t + 1, Nat.succ_lt_succ ht⟩)) R).val *
            (Ms ⟨t + 1, hj⟩ *
              (Gs ⟨t + 1, hj⟩ : Matrix (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hj⟩))
                (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hj⟩)) R))) =
          Ms ⟨t + 1, hj⟩ *
            (Gs ⟨t + 1, hj⟩ : Matrix (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hj⟩))
              (Fin (dims ⟨t + 1 + 1, Nat.succ_lt_succ hj⟩)) R) := by
        rw [← Matrix.mul_assoc]
        simp
      rw [hcancel]

/-- Joint distribution of a composable rectangular `k`-tuple with i.i.d. entries distributed
according to `ξ i` in each factor. -/
noncomputable def rectIIDMatrixTuplePMF {R : Type*} [Finite R]
    {k : ℕ} (dims : Fin (k + 1) → ℕ) (ξ : Fin k → PMF R) :
    PMF (RectTuple R dims) :=
  let _ : Fintype R := Fintype.ofFinite R
  prodPMF fun i : Fin k =>
    iidMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ξ i)

/-- Definitional unfolding of `rectIIDMatrixTuplePMF`. -/
lemma rectIIDMatrixTuplePMF_def {R : Type*} [Fintype R]
    {k : ℕ} (dims : Fin (k + 1) → ℕ) (ξ : Fin k → PMF R) :
    rectIIDMatrixTuplePMF dims ξ =
      prodPMF fun i : Fin k =>
        iidMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ξ i) := by
  unfold rectIIDMatrixTuplePMF
  convert rfl

/-- Joint distribution of a composable rectangular `k`-tuple of independent uniform matrices. -/
noncomputable def rectUniformMatrixTuplePMF (R : Type*) [Finite R] [Nonempty R]
    {k : ℕ} (dims : Fin (k + 1) → ℕ) :
    PMF (RectTuple R dims) :=
  let _ : Fintype R := Fintype.ofFinite R
  prodPMF fun i : Fin k =>
    uniformMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) R

/-- Definitional unfolding of `rectUniformMatrixTuplePMF`. -/
lemma rectUniformMatrixTuplePMF_def (R : Type*) [Fintype R] [Nonempty R]
    {k : ℕ} (dims : Fin (k + 1) → ℕ) :
    rectUniformMatrixTuplePMF R dims =
      prodPMF fun i : Fin k =>
        uniformMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) R := by
  unfold rectUniformMatrixTuplePMF
  convert rfl

/-- Distribution of the rectangular telescoping `k`-tuple `(M_0 G_0, G_0⁻¹ M_1 G_1, ...)` for
composable subgroups `H i ≤ GL(dims (i + 1), R)`. -/
noncomputable def rectTelescopingTuplePMF {R : Type*} [Ring R] [Finite R]
    {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin k → PMF R) :
    PMF (RectTuple R dims) :=
  let _ : Fintype R := Fintype.ofFinite R
  let _ : ∀ i : Fin k, Fintype (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
    fun _ => Fintype.ofFinite _
  (rectIIDMatrixTuplePMF dims ξ).bind fun Ms =>
    (prodPMF fun i : Fin k => haarSubgroupPMF (H i)).map fun Gs =>
      rectTelescopingTuple Ms Gs

/-- Definitional unfolding of `rectTelescopingTuplePMF`. -/
lemma rectTelescopingTuplePMF_def {R : Type*} [Ring R] [Finite R]
    {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin k → PMF R) :
    rectTelescopingTuplePMF dims H ξ =
      let _ : ∀ i : Fin k, Fintype (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
        fun _ => Fintype.ofFinite _
      (rectIIDMatrixTuplePMF dims ξ).bind fun Ms =>
        (prodPMF fun i : Fin k => haarSubgroupPMF (H i)).map fun Gs =>
          rectTelescopingTuple Ms Gs := by
  unfold rectTelescopingTuplePMF
  convert rfl

/-- The nested flag of column spans `j ↦ colSpan (rectPartialProd Ms j)` wrapped as an antitone
sequence of submodules of `R^(dims 0)`. -/
def rectColSpanFlag [CommRing R] {k : ℕ} {dims : Fin (k + 1) → ℕ} (Ms : RectTuple R dims) :
    { S : Fin k → Submodule R (Fin (dims ⟨0, Nat.zero_lt_succ k⟩) → R) // Antitone S } :=
  ⟨fun j => colSpan (rectPartialProd Ms j), colSpan_rectPartialProd_anti Ms⟩

/-- Two rectangular matrix tuples have equal `rectColSpanFlag` iff their partial-product column
spans match at every index. -/
theorem rectColSpanFlag_eq_iff [CommRing R] {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (Ms₁ Ms₂ : RectTuple R dims) :
    rectColSpanFlag Ms₁ = rectColSpanFlag Ms₂ ↔
      ∀ j : Fin k, colSpan (rectPartialProd Ms₁ j) = colSpan (rectPartialProd Ms₂ j) := by
  unfold rectColSpanFlag
  rw [Subtype.ext_iff, funext_iff]

/-- Distribution of the final rectangular matrix product `M_0 * ⋯ * M_{k-1}` (`0 < k`) for a
composable tuple with i.i.d. entries distributed according to `ξ i`. -/
noncomputable def rectIIDMatrixProdPMF {R : Type*} [Ring R] [Finite R]
    {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ) (ξ : Fin k → PMF R) :
    PMF (Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨(k - 1) + 1, Nat.succ_lt_succ (Nat.sub_lt hk zero_lt_one)⟩)) R) :=
  (rectIIDMatrixTuplePMF dims ξ).map fun Ms =>
    rectPartialProd Ms ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩

/-- Definitional unfolding of `rectIIDMatrixProdPMF`. -/
lemma rectIIDMatrixProdPMF_def {R : Type*} [Ring R] [Finite R]
    {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ) (ξ : Fin k → PMF R) :
    rectIIDMatrixProdPMF hk dims ξ =
      (rectIIDMatrixTuplePMF dims ξ).map fun Ms =>
        rectPartialProd Ms ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  unfold rectIIDMatrixProdPMF
  rfl

/-- Distribution of the final rectangular matrix product `U_0 * ⋯ * U_{k-1}` (`0 < k`) of
independent uniform rectangular matrices. -/
noncomputable def rectUniformMatrixProdPMF (R : Type*) [Ring R] [Finite R] [Nonempty R]
    {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ) :
    PMF (Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨(k - 1) + 1, Nat.succ_lt_succ (Nat.sub_lt hk zero_lt_one)⟩)) R) :=
  (rectUniformMatrixTuplePMF R dims).map fun Us =>
    rectPartialProd Us ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩

/-- Definitional unfolding of `rectUniformMatrixProdPMF`. -/
lemma rectUniformMatrixProdPMF_def (R : Type*) [Ring R] [Finite R] [Nonempty R]
    {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ) :
    rectUniformMatrixProdPMF R hk dims =
      (rectUniformMatrixTuplePMF R dims).map fun Us =>
        rectPartialProd Us ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  unfold rectUniformMatrixProdPMF
  rfl

end RectangularProductsAndFlags

end Papers.arxiv_2609_10899
