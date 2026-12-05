module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25042.LeastSquaresCompilation
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Counterexamples to Statement and Proof Discrepancies in `arXiv:2604.25042v1`

This module formalizes under standard Lean axioms explicit genuine-carrier counterexamples on
`SU(2^n)` (`Matrix.specialUnitaryGroup`), code-basis isometries `K ∈ U(2^n)`
(`IsCodeBasisIsometry`), special unitary Lie algebras `su(2^n)` (`LieAlgebra.Unitary.su`),
Hilbert--Schmidt orthogonal projections (`projAccessible`), incompatibility and stabilizer maps
(`incompatibilityMap`, `stabilizerInclusion`), and matrix exponentials (`NormedSpace.exp`) refuting
three claims in `arXiv:2604.25042v1` using the canonical definitions from `CodeBasis`,
`CodesAndSubalgebras`, and `LeastSquaresCompilation`.

## Main declarations

* `Papers.arxiv_2604_25042.codeBasisPerm`, `Papers.arxiv_2604_25042.codePermK`,
  `Papers.arxiv_2604_25042.codeEncC`, `Papers.arxiv_2604_25042.codePermK_isCodeBasisIsometry`:
  even 3-cycle permutation `K ∈ SU(4)` witnessing `IsCodeBasisIsometry (by decide : 1 ≤ 2)` and
  encoding circuit `C = Kᴴ ∈ SU(4)` with `C * K = 1`.
* `Papers.arxiv_2604_25042.witness1aHam`,
  `Papers.arxiv_2604_25042.counterexample_stabilizer_equivalence_noninjective`,
  `Papers.arxiv_2604_25042.witness1bHam`,
  `Papers.arxiv_2604_25042.counterexample_stabilizer_equivalence_trace_split`:
  Counterexamples 1a and 1b refuting necessity in Theorem 3.13 (`thm:stabilizer-equivalence`).
* `Papers.arxiv_2604_25042.simNorm`, `Papers.arxiv_2604_25042.err2Subalgebra`,
  `Papers.arxiv_2604_25042.err2TargetH`, `Papers.arxiv_2604_25042.projAccessible_err2TargetH`,
  `Papers.arxiv_2604_25042.rodriguesCurve`, `Papers.arxiv_2604_25042.exp_smul_err2GenE`,
  `Papers.arxiv_2604_25042.counterexample_unitary_error_bound`:
  unital sub-multiplicative similarity norm `simNorm` and Counterexample 2 refuting Theorem 3.25
  (`thm:unitary-error`).
* `Papers.arxiv_2604_25042.pauliZSu2`, `Papers.arxiv_2604_25042.err3Subalgebra1`,
  `Papers.arxiv_2604_25042.counterexample_basis_inspection_failure`,
  `Papers.arxiv_2604_25042.err3OffDiag`, `Papers.arxiv_2604_25042.err3SubalgebraOff`,
  `Papers.arxiv_2604_25042.counterexample_zero_upper_block_not_in_range`,
  `Papers.arxiv_2604_25042.err3Subalgebra2`,
  `Papers.arxiv_2604_25042.counterexample_residual_not_isometry`:
  Counterexamples 3a, 3b, and 3c refuting the basis-inspection and isometric normal-equation steps
  in the proof of Theorem 3.27 (`thm:improved-complexity`).

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`):
* Theorem 3.13 (`thm:stabilizer-equivalence`, lines 424–438): Counterexamples 1a and 1b.
* Theorem 3.25 (`thm:unitary-error`, lines 605–624): Counterexample 2.
* Proof of Theorem 3.27 (`thm:improved-complexity`, lines 673–708): Counterexamples 3a, 3b, 3c.

## Formalization Notes

1. Theorem 3.13 (`thm:stabilizer-equivalence`): necessity of
   `H = C K (H_logical ⊕ 0) Kᴴ Cᴴ + C K (0 ⊕ H_stab) Kᴴ Cᴴ` fails both by `2πi`-periodicity of
   `exp` on `su(2^k)` (`witness1aHam`) and by nonzero complementary block traces (`witness1bHam`).
2. Theorem 3.25 (`thm:unitary-error`): `V = proj_ℋ H` is orthogonal in Hilbert--Schmidt norm rather
   than an arbitrary sub-multiplicative norm `‖·‖`, so `‖V‖` can exceed `‖H‖` and violate
   `‖exp H - exp V‖ ≤ ‖H - V‖ exp(‖H‖)`.
3. Proof of Theorem 3.27 (`thm:improved-complexity`, lines 673–708): basis-element block inspection
   misses linear combinations in `(Cᴴ ℋ C) ∩ im(A)` and misclassifies matrices with nonzero
   off-diagonal blocks (for both `Kᴴ v K` and `K v Kᴴ`), while `(M ∘ A)` fails to be an isometry on
   `(ker(M ∘ A))⊥`, falsifying `(M ∘ A)ᴴ (M ∘ A) = I`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25042

open scoped Matrix ComplexConjugate InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private Finite-Index, Lie-Span, and Exponential Helpers -/

private abbrev s0 : Fin (2 ^ 2 - 2 ^ 1) := ⟨0, by decide⟩
private abbrev s1 : Fin (2 ^ 2 - 2 ^ 1) := ⟨1, by decide⟩

private lemma forall_fin22 {P : Fin (2 ^ 2) → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := fun i => by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma forall_fin21 {P : Fin (2 ^ 1) → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := fun i => by
  rcases i with ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

private lemma forall_fin22_sub {P : Fin (2 ^ 2 - 2 ^ 1) → Prop}
    (h0 : P s0) (h1 : P s1) : ∀ i, P i := fun i => by
  rcases i with ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

private lemma sum_fin22 {β : Type*} [AddCommMonoid β] (f : Fin (2 ^ 2) → β) :
    (∑ i : Fin (2 ^ 2), f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private lemma sum_fin21 {β : Type*} [AddCommMonoid β] (f : Fin (2 ^ 1) → β) :
    (∑ i : Fin (2 ^ 1), f i) = f 0 + f 1 := Fin.sum_univ_two f

private lemma sum_fin22_sub {β : Type*} [AddCommMonoid β] (f : Fin (2 ^ 2 - 2 ^ 1) → β) :
    (∑ i : Fin (2 ^ 2 - 2 ^ 1), f i) = f s0 + f s1 := Fin.sum_univ_two f

private lemma exp_two_pi_mul_I_normed : NormedSpace.exp (2 * ↑Real.pi * Complex.I) = 1 := by
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]

private lemma exp_neg_two_pi_mul_I_normed : NormedSpace.exp (-2 * ↑Real.pi * Complex.I) = 1 := by
  rw [← Complex.exp_eq_exp_ℂ, show -2 * ↑Real.pi * Complex.I = -(2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma norm_ofReal_mul_I (r : ℝ) : ‖(r : ℂ) * Complex.I‖ = |r| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma exp_diag_fin21_eq_one {a b : ℂ} (ha : NormedSpace.exp a = 1)
    (hb : NormedSpace.exp b = 1) :
    NormedSpace.exp (Matrix.diagonal (![a, b] : Fin (2 ^ 1) → ℂ)) = 1 := by
  rw [Matrix.exp_diagonal]
  rw [show NormedSpace.exp (![a, b] : Fin (2 ^ 1) → ℂ) = 1 from
    funext (forall_fin21 (by simp [ha]) (by simp [hb]))]
  exact Matrix.diagonal_one

private lemma exp_diag_fin22_sub_eq_one {a b : ℂ} (ha : NormedSpace.exp a = 1)
    (hb : NormedSpace.exp b = 1) :
    NormedSpace.exp (Matrix.diagonal (![a, b] : Fin (2 ^ 2 - 2 ^ 1) → ℂ)) = 1 := by
  rw [Matrix.exp_diagonal]
  rw [show NormedSpace.exp (![a, b] : Fin (2 ^ 2 - 2 ^ 1) → ℂ) = 1 from
    funext (forall_fin22_sub (by simp [s0, ha]) (by simp [s1, hb]))]
  exact Matrix.diagonal_one

private def abelianSpanLiePair (X₁ X₂ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hcomm : ⁅X₁, X₂⁆ = 0) : LieSubalgebra ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) where
  carrier := (Submodule.span ℝ {X₁, X₂} : Set (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ))
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  smul_mem' r _ ha := Submodule.smul_mem _ r ha
  lie_mem' {A B} hA hB := by
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hA
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hB
    have h21 : ⁅X₂, X₁⁆ = 0 := by rw [← lie_skew, hcomm, neg_zero]
    rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, hcomm, h21]
    simp

private lemma mem_lieSpan_pair_of_commute {X₁ X₂ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ}
    (hcomm : ⁅X₁, X₂⁆ = 0) (W : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    W ∈ LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) {X₁, X₂} ↔
      ∃ a b : ℝ, W = a • X₁ + b • X₂ := by
  refine ⟨fun hW => ?_, ?_⟩
  · have hsub : ({X₁, X₂} : Set (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) ⊆
        abelianSpanLiePair X₁ X₂ hcomm := by
      rintro Y (rfl | rfl) <;> exact Submodule.subset_span (by simp)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (LieSubalgebra.lieSpan_le.mpr hsub hW)
    exact ⟨a, b, hab.symm⟩
  · rintro ⟨a, b, rfl⟩
    let L := LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) {X₁, X₂}
    exact L.add_mem (L.smul_mem a (LieSubalgebra.subset_lieSpan (by simp)))
      (L.smul_mem b (LieSubalgebra.subset_lieSpan (by simp)))

private lemma mem_lieSpan_singleton_iff (E W : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    W ∈ LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) {E} ↔
      ∃ r : ℝ, W = r • E := by
  rw [← Set.pair_eq_singleton E, mem_lieSpan_pair_of_commute (lie_self E)]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a + b, by rw [h, add_smul]⟩, fun ⟨r, h⟩ => ⟨r, 0, by simp [h]⟩⟩

private lemma dse21_inl (i : Fin (2 ^ 1)) :
    directSumEquiv 2 1 (by decide) (Sum.inl i) = ⟨i.1, by omega⟩ :=
  Fin.ext (directSumEquiv_inl 2 1 (by decide) i)

private lemma dse21_inr (j : Fin (2 ^ 2 - 2 ^ 1)) :
    directSumEquiv 2 1 (by decide) (Sum.inr j) = ⟨2 + j.1, by omega⟩ :=
  Fin.ext (directSumEquiv_inr 2 1 (by decide) j)

private lemma reindex_directSumMatrix21 (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (D : Matrix (Fin (2 ^ 2 - 2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ) :
    (directSumMatrix (by decide : 1 ≤ 2) A D).reindex
        (directSumEquiv 2 1 (by decide)).symm (directSumEquiv 2 1 (by decide)).symm =
      Matrix.fromBlocks A 0 0 D := by
  ext i j; simp [directSumMatrix_def]

private lemma directSumMatrix21_zero_zero (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (D : Matrix (Fin (2 ^ 2 - 2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ) :
    directSumMatrix (by decide : 1 ≤ 2) A D 0 0 = A 0 0 := by
  have h0 : (0 : Fin (2 ^ 2)) = directSumEquiv 2 1 (by decide) (Sum.inl 0) := (dse21_inl 0).symm
  conv_lhs => rw [h0]
  exact directSumMatrix_apply_inl_inl (by decide : 1 ≤ 2) A D 0 0

private lemma mem_ker_incompatibilityMap_iff {C : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ 2)))
    (v : LieAlgebra.Unitary.su (Fin (2 ^ 2))) :
    v ∈ LinearMap.ker (incompatibilityMap hC ℋ hℋ).toLinearMap ↔ C * v.1 * Cᴴ ∈ ℋ := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, incompatibilityMap_apply, sub_eq_zero,
    projAccessible_eq_self_iff, unitaryConjSu_apply]

/-! ### Section 1: Two-Qubit Code Setup and Counterexamples to Stabilizer Equivalence -/

/-- Even 3-cycle permutation `(1 3 2)` on `Fin (2 ^ 2)` sending `(0, 1, 2, 3) ↦ (0, 3, 1, 2)`. -/
def codeBasisPerm : Equiv.Perm (Fin (2 ^ 2)) := Equiv.swap 1 3 * Equiv.swap 3 2

/-- Special unitary permutation matrix `K` on `ℂ⁴` mapping `|ψ⟩ ⊕ |0⟩₂ ↦ |ψ⟩ ⊗ |0⟩`. -/
def codePermK : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := codeBasisPerm.permMatrix ℂ

/-- Special unitary encoding matrix `C = Kᴴ ∈ SU(4)` satisfying `C * K = 1`. -/
def codeEncC : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := codePermKᴴ

private lemma sign_codeBasisPerm : Equiv.Perm.sign codeBasisPerm = 1 := by
  rw [codeBasisPerm, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

/-- `codePermK` belongs to the special unitary group `SU(4)`. -/
theorem codePermK_mem_specialUnitaryGroup :
    codePermK ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, codePermK,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  · rw [codePermK, Matrix.det_permutation, sign_codeBasisPerm, Units.val_one, Int.cast_one]

/-- `codePermK` belongs to the unitary group `U(4)`. -/
theorem codePermK_mem_unitaryGroup :
    codePermK ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup codePermK_mem_specialUnitaryGroup

/-- `codePermK` sends `ketDirectSumZero (by decide : 1 ≤ 2) ψ` to
`ketAncillaZero (by decide : 1 ≤ 2) ψ` for every single-qubit state `ψ`. -/
theorem codePermK_mulVec_ketDirectSumZero (ψ : Fin (2 ^ 1) → ℂ) :
    codePermK *ᵥ ketDirectSumZero (by decide : 1 ≤ 2) ψ =
      ketAncillaZero (by decide : 1 ≤ 2) ψ := by
  have hte : ∀ (a : Fin (2 ^ 1)) (b : Fin (2 ^ (2 - 1))),
      tensorEquiv 2 1 (by decide) (a, b) = ⟨a.1 * 2 + b.1, by omega⟩ := fun a b => by
    ext; exact tensorEquiv_val 2 1 (by decide) a b
  ext r
  obtain ⟨⟨i, j⟩, rfl⟩ := (tensorEquiv 2 1 (by decide)).surjective r
  rw [codePermK, Matrix.permMatrix_mulVec, ketAncillaZero_tensorEquiv]
  change ketDirectSumZero (by decide : 1 ≤ 2) ψ
    (codeBasisPerm (tensorEquiv 2 1 (by decide) (i, j))) = if j = 0 then ψ i else 0
  revert i j
  refine forall_fin21 (forall_fin21 ?_ ?_) (forall_fin21 ?_ ?_)
  · have h : codeBasisPerm (tensorEquiv 2 1 (by decide) (0, 0)) =
        directSumEquiv 2 1 (by decide) (Sum.inl 0) := by rw [hte, dse21_inl]; decide
    rw [h, ketDirectSumZero_inl]; simp
  · have h : codeBasisPerm (tensorEquiv 2 1 (by decide) (0, 1)) =
        directSumEquiv 2 1 (by decide) (Sum.inr s1) := by rw [hte, dse21_inr]; decide
    rw [h, ketDirectSumZero_inr]; simp
  · have h : codeBasisPerm (tensorEquiv 2 1 (by decide) (1, 0)) =
        directSumEquiv 2 1 (by decide) (Sum.inl 1) := by rw [hte, dse21_inl]; decide
    rw [h, ketDirectSumZero_inl]; simp
  · have h : codeBasisPerm (tensorEquiv 2 1 (by decide) (1, 1)) =
        directSumEquiv 2 1 (by decide) (Sum.inr s0) := by rw [hte, dse21_inr]; decide
    rw [h, ketDirectSumZero_inr]; simp

/-- `codePermK` is a genuine code-basis isometry (`IsCodeBasisIsometry`) for `n = 2`, `k = 1`. -/
theorem codePermK_isCodeBasisIsometry :
    IsCodeBasisIsometry (by decide : 1 ≤ 2) codePermK :=
  (isCodeBasisIsometry_iff (by decide : 1 ≤ 2) codePermK).mpr
    ⟨codePermK_mem_unitaryGroup, codePermK_mulVec_ketDirectSumZero⟩

/-- `codeEncC` belongs to the special unitary group `SU(4)`. -/
theorem codeEncC_mem_specialUnitaryGroup :
    codeEncC ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, codeEncC,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp codePermK_mem_unitaryGroup)
  · rw [codeEncC, Matrix.det_conjTranspose,
      (Matrix.mem_specialUnitaryGroup_iff.mp codePermK_mem_specialUnitaryGroup).2, star_one]

/-- `codeEncC` belongs to the unitary group `U(4)`. -/
theorem codeEncC_mem_unitaryGroup :
    codeEncC ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup codeEncC_mem_specialUnitaryGroup

/-- `codeEncC` and `codePermK` satisfy `C * K = 1`. -/
theorem codeEncC_mul_codePermK : codeEncC * codePermK = 1 := by
  simpa only [codeEncC, Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp codePermK_mem_unitaryGroup)

/-- `codeEncC` maps `ketAncillaZero (by decide : 1 ≤ 2) ψ` back to
`ketDirectSumZero (by decide : 1 ≤ 2) ψ`. -/
theorem codeEncC_mulVec_ketAncillaZero (ψ : Fin (2 ^ 1) → ℂ) :
    codeEncC *ᵥ ketAncillaZero (by decide : 1 ≤ 2) ψ =
      ketDirectSumZero (by decide : 1 ≤ 2) ψ := by
  rw [← codePermK_mulVec_ketDirectSumZero ψ, Matrix.mulVec_mulVec, codeEncC_mul_codePermK,
    Matrix.one_mulVec]

private lemma conj_codeEncC_codePermK (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    codeEncC * codePermK * X * codePermKᴴ * codeEncCᴴ = X := by
  have hright : codePermKᴴ * codeEncCᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, codeEncC_mul_codePermK, Matrix.conjTranspose_one]
  rw [codeEncC_mul_codePermK, one_mul, Matrix.mul_assoc, hright, Matrix.mul_one]

private lemma stabilizerEmbed_codeEncC_codePermK
    (H_stab : Matrix (Fin (2 ^ 2 - 2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ) :
    stabilizerEmbed (by decide : 1 ≤ 2) codeEncC codePermK H_stab =
      directSumMatrix (by decide : 1 ≤ 2) 0 H_stab := by
  rw [stabilizerEmbed_def, conj_codeEncC_codePermK]

private lemma directSumMatrix_preserves_codeSubspace_and_orthogonal
    (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (D : Matrix (Fin (2 ^ 2 - 2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ) :
    (∀ v ∈ codeSubspace (by decide : 1 ≤ 2) codeEncC,
      (directSumMatrix (by decide : 1 ≤ 2) A D).toEuclideanLin v ∈
        codeSubspace (by decide : 1 ≤ 2) codeEncC) ∧
    (∀ v ∈ (codeSubspace (by decide : 1 ≤ 2) codeEncC)ᗮ,
      (directSumMatrix (by decide : 1 ≤ 2) A D).toEuclideanLin v ∈
        (codeSubspace (by decide : 1 ≤ 2) codeEncC)ᗮ) :=
  (preserves_codeSubspace_and_orthogonal_iff_exists_directSumMatrix
    codeEncC_mem_unitaryGroup codePermK_isCodeBasisIsometry _).mpr
    ⟨A, D, (conj_codeEncC_codePermK _).symm⟩

private lemma not_stabilizer_decomp_of_zero_zero_ne
    {H : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ} (h00 : H 0 0 ≠ 0) :
    ¬ ∃ H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2 - 2 ^ 1)),
      H = naivePhysicalHamiltonian (by decide : 1 ≤ 2) codeEncC codePermK 0 +
        stabilizerEmbed (by decide : 1 ≤ 2) codeEncC codePermK H_stab := by
  rintro ⟨H_stab, _, h_eq⟩
  rw [naivePhysicalHamiltonian_zero, zero_add, stabilizerEmbed_codeEncC_codePermK] at h_eq
  have h00' := congrArg (fun M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ => M 0 0) h_eq
  rw [directSumMatrix21_zero_zero, Matrix.zero_apply] at h00'
  exact h00 h00'

/-- Logical `2 × 2` block `diag(2πi, -2πi)` in `su(2)` whose matrix exponential is `1`. -/
def witness1aBlock : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
  Matrix.diagonal ![2 * ↑Real.pi * Complex.I, -2 * ↑Real.pi * Complex.I]

/-- `witness1aBlock` belongs to `su(2)`. -/
theorem witness1aBlock_mem_su : witness1aBlock ∈ LieAlgebra.Unitary.su (Fin (2 ^ 1)) := by
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    refine forall_fin21 (forall_fin21 ?_ ?_) (forall_fin21 ?_ ?_) <;>
      simp [witness1aBlock, Matrix.conjTranspose_apply]
  · rw [Matrix.trace, sum_fin21]; simp [witness1aBlock]

/-- Block-diagonal Hamiltonian `diag(2πi, -2πi, 0, 0)` in `su(4)` for Counterexample 1a. -/
def witness1aHam : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  directSumMatrix (by decide : 1 ≤ 2) witness1aBlock 0

/-- Definitional formula for `witness1aHam`. -/
theorem witness1aHam_def :
    witness1aHam = directSumMatrix (by decide : 1 ≤ 2) witness1aBlock 0 := by rfl

/-- `witness1aHam` belongs to `su(4)`. -/
theorem witness1aHam_mem_su : witness1aHam ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  directSumMatrix_left_mem_su (by decide : 1 ≤ 2) witness1aBlock_mem_su

private lemma exp_witness1aHam : NormedSpace.exp witness1aHam = 1 := by
  rw [witness1aHam, directSumMatrix_exp, witness1aBlock,
    exp_diag_fin21_eq_one exp_two_pi_mul_I_normed exp_neg_two_pi_mul_I_normed,
    NormedSpace.exp_zero, directSumMatrix_one]

/-- Non-injectivity counterexample to necessity of stabilizer decomposition: `codeEncC ∈ SU(4)` and
`codePermK` (`IsCodeBasisIsometry`) define a two-qubit code, `0 ∈ su(2)` is a logical Hamiltonian,
and `witness1aHam ∈ su(4)` is block-diagonal across `codeSubspace ⊕ codeSubspaceᗮ` with identical
codespace exponential action to `naivePhysicalHamiltonian ... 0`, yet admits no `H_stab ∈ su(2)`
with `witness1aHam = naivePhysicalHamiltonian ... 0 + stabilizerEmbed ... H_stab`. -/
theorem counterexample_stabilizer_equivalence_noninjective :
    codeEncC ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ ∧
      IsCodeBasisIsometry (by decide : 1 ≤ 2) codePermK ∧
      (0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ∈ LieAlgebra.Unitary.su (Fin (2 ^ 1)) ∧
      witness1aHam ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) ∧
      (∀ v ∈ codeSubspace (by decide : 1 ≤ 2) codeEncC,
        witness1aHam.toEuclideanLin v ∈ codeSubspace (by decide : 1 ≤ 2) codeEncC) ∧
      (∀ v ∈ (codeSubspace (by decide : 1 ≤ 2) codeEncC)ᗮ,
        witness1aHam.toEuclideanLin v ∈ (codeSubspace (by decide : 1 ≤ 2) codeEncC)ᗮ) ∧
      (∀ ψ : Fin (2 ^ 1) → ℂ,
        NormedSpace.exp witness1aHam *ᵥ (codeEncC *ᵥ ketAncillaZero (by decide : 1 ≤ 2) ψ) =
          NormedSpace.exp (naivePhysicalHamiltonian (by decide : 1 ≤ 2) codeEncC codePermK 0) *ᵥ
            (codeEncC *ᵥ ketAncillaZero (by decide : 1 ≤ 2) ψ)) ∧
      ¬ ∃ H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2 - 2 ^ 1)),
        witness1aHam =
          naivePhysicalHamiltonian (by decide : 1 ≤ 2) codeEncC codePermK 0 +
            stabilizerEmbed (by decide : 1 ≤ 2) codeEncC codePermK H_stab := by
  have hblk := directSumMatrix_preserves_codeSubspace_and_orthogonal witness1aBlock 0
  refine ⟨codeEncC_mem_specialUnitaryGroup, codePermK_isCodeBasisIsometry,
    (LieAlgebra.Unitary.su _).zero_mem, witness1aHam_mem_su, hblk.1, hblk.2, ?_, ?_⟩
  · intro ψ; rw [exp_witness1aHam, naivePhysicalHamiltonian_zero, NormedSpace.exp_zero]
  · refine not_stabilizer_decomp_of_zero_zero_ne ?_
    rw [witness1aHam, directSumMatrix21_zero_zero]
    simp [witness1aBlock, Real.pi_ne_zero]

/-- Logical `2 × 2` block `diag(2πi, 0)` with nonvanishing trace `2πi` for Counterexample 1b. -/
def witness1bLogicalBlock : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
  Matrix.diagonal ![2 * ↑Real.pi * Complex.I, 0]

/-- Stabilizer `2 × 2` block `diag(-2πi, 0)` balancing the trace in Counterexample 1b. -/
def witness1bStabBlock : Matrix (Fin (2 ^ 2 - 2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ :=
  Matrix.diagonal ![-2 * ↑Real.pi * Complex.I, 0]

/-- Block-diagonal Hamiltonian `diag(2πi, 0, -2πi, 0)` in `su(4)` for Counterexample 1b. -/
def witness1bHam : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  directSumMatrix (by decide : 1 ≤ 2) witness1bLogicalBlock witness1bStabBlock

/-- Definitional formula for `witness1bHam`. -/
theorem witness1bHam_def :
    witness1bHam =
      directSumMatrix (by decide : 1 ≤ 2) witness1bLogicalBlock witness1bStabBlock := by rfl

/-- `witness1bHam` belongs to `su(4)`. -/
theorem witness1bHam_mem_su : witness1bHam ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) := by
  rw [witness1bHam, directSumMatrix_mem_su_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    refine forall_fin21 (forall_fin21 ?_ ?_) (forall_fin21 ?_ ?_) <;>
      simp [witness1bLogicalBlock, Matrix.conjTranspose_apply]
  · apply Matrix.ext
    refine forall_fin22_sub (forall_fin22_sub ?_ ?_) (forall_fin22_sub ?_ ?_) <;>
      simp [s0, s1, witness1bStabBlock, Matrix.conjTranspose_apply]
  · rw [Matrix.trace, sum_fin21, Matrix.trace, sum_fin22_sub]
    simp [witness1bLogicalBlock, witness1bStabBlock, s0, s1]

private lemma exp_witness1bHam : NormedSpace.exp witness1bHam = 1 := by
  rw [witness1bHam, directSumMatrix_exp, witness1bLogicalBlock, witness1bStabBlock,
    exp_diag_fin21_eq_one exp_two_pi_mul_I_normed NormedSpace.exp_zero,
    exp_diag_fin22_sub_eq_one exp_neg_two_pi_mul_I_normed NormedSpace.exp_zero,
    directSumMatrix_one]

/-- Trace-splitting counterexample to necessity of stabilizer decomposition: `witness1bHam ∈ su(4)`
is block-diagonal across `codeSubspace ⊕ codeSubspaceᗮ` and acts identically to
`naivePhysicalHamiltonian ... 0` on `codeSubspace`, yet its logical block has nonzero trace
(outside `su(2)`) and `witness1bHam` admits no stabilizer decomposition. -/
theorem counterexample_stabilizer_equivalence_trace_split :
    codeEncC ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ ∧
      IsCodeBasisIsometry (by decide : 1 ≤ 2) codePermK ∧
      (0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ∈ LieAlgebra.Unitary.su (Fin (2 ^ 1)) ∧
      witness1bHam ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) ∧
      Matrix.trace witness1bLogicalBlock ≠ 0 ∧
      witness1bLogicalBlock ∉ LieAlgebra.Unitary.su (Fin (2 ^ 1)) ∧
      (∀ v ∈ codeSubspace (by decide : 1 ≤ 2) codeEncC,
        witness1bHam.toEuclideanLin v ∈ codeSubspace (by decide : 1 ≤ 2) codeEncC) ∧
      (∀ v ∈ (codeSubspace (by decide : 1 ≤ 2) codeEncC)ᗮ,
        witness1bHam.toEuclideanLin v ∈ (codeSubspace (by decide : 1 ≤ 2) codeEncC)ᗮ) ∧
      (∀ ψ : Fin (2 ^ 1) → ℂ,
        NormedSpace.exp witness1bHam *ᵥ (codeEncC *ᵥ ketAncillaZero (by decide : 1 ≤ 2) ψ) =
          NormedSpace.exp (naivePhysicalHamiltonian (by decide : 1 ≤ 2) codeEncC codePermK 0) *ᵥ
            (codeEncC *ᵥ ketAncillaZero (by decide : 1 ≤ 2) ψ)) ∧
      ¬ ∃ H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2 - 2 ^ 1)),
        witness1bHam =
          naivePhysicalHamiltonian (by decide : 1 ≤ 2) codeEncC codePermK 0 +
            stabilizerEmbed (by decide : 1 ≤ 2) codeEncC codePermK H_stab := by
  have htr : Matrix.trace witness1bLogicalBlock = 2 * ↑Real.pi * Complex.I := by
    rw [Matrix.trace, sum_fin21]; simp [witness1bLogicalBlock]
  have htr_ne : Matrix.trace witness1bLogicalBlock ≠ 0 := by rw [htr]; simp [Real.pi_ne_zero]
  have hblk :=
    directSumMatrix_preserves_codeSubspace_and_orthogonal witness1bLogicalBlock witness1bStabBlock
  refine ⟨codeEncC_mem_specialUnitaryGroup, codePermK_isCodeBasisIsometry,
    (LieAlgebra.Unitary.su _).zero_mem, witness1bHam_mem_su, htr_ne,
    fun hmem => htr_ne (LieAlgebra.Unitary.mem_su.mp hmem).2, hblk.1, hblk.2, ?_, ?_⟩
  · intro ψ; rw [exp_witness1bHam, naivePhysicalHamiltonian_zero, NormedSpace.exp_zero]
  · refine not_stabilizer_decomp_of_zero_zero_ne ?_
    rw [witness1bHam, directSumMatrix21_zero_zero]
    simp [witness1bLogicalBlock, Real.pi_ne_zero]

/-! ### Section 2: Accessible Projection, Rodrigues Formula, and Unitary Error Counterexample -/

/-- Generator `E ∈ su(4)` spanning the 1-dimensional accessible Lie subalgebra `ℋ` in
Counterexample 2. -/
def err2GenE : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun i j : Fin (2 ^ 2) =>
    match i.val, j.val with
    | 0, 0 => Complex.I | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | 2, 2 => -Complex.I
    | _, _ => 0

/-- Entrywise evaluation of `err2GenE`. -/
@[simp, grind =]
theorem err2GenE_apply (i j : Fin (2 ^ 2)) :
    err2GenE i j =
      match i.val, j.val with
      | 0, 0 => Complex.I | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | 2, 2 => -Complex.I
      | _, _ => 0 := by rfl

/-- `err2GenE` belongs to `su(4)`. -/
theorem err2GenE_mem_su : err2GenE ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) := by
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    refine forall_fin22 (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_)
      (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_) <;>
      simp [err2GenE_apply, Matrix.conjTranspose_apply]
  · rw [Matrix.trace, sum_fin22]; simp [err2GenE_apply]

/-- 1-dimensional accessible Lie subalgebra `ℋ = ℝ ∙ err2GenE ≤ su(4)`. -/
def err2Subalgebra : LieSubalgebra ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) {err2GenE}

/-- `err2Subalgebra` is a Lie subalgebra of `su(4)`. -/
theorem err2Subalgebra_le_su : err2Subalgebra ≤ LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  LieSubalgebra.lieSpan_le.mpr (Set.singleton_subset_iff.mpr err2GenE_mem_su)

/-- Membership in `err2Subalgebra` characterizes real scalar multiples of `err2GenE`. -/
theorem mem_err2Subalgebra_iff (W : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    W ∈ err2Subalgebra ↔ ∃ r : ℝ, W = r • err2GenE :=
  mem_lieSpan_singleton_iff err2GenE W

private lemma err2TargetHMat_mem_su :
    (Matrix.diagonal ![Complex.I, 0, -Complex.I, 0] : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ∈
      LieAlgebra.Unitary.su (Fin (2 ^ 2)) := by
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    refine forall_fin22 (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_)
      (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_) <;>
      simp [Matrix.conjTranspose_apply]
  · rw [Matrix.trace, sum_fin22]; simp

/-- Target Hamiltonian `H = diag(i, 0, -i, 0) ∈ su(4)` for Counterexample 2. -/
def err2TargetH : LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  ⟨Matrix.diagonal ![Complex.I, 0, -Complex.I, 0], err2TargetHMat_mem_su⟩

/-- Underlying matrix of `err2TargetH`. -/
@[simp, grind =]
theorem coe_err2TargetH :
    err2TargetH.1 = Matrix.diagonal ![Complex.I, 0, -Complex.I, 0] := by rfl

/-- Explicit projection element `V = (1 / 3) • err2GenE ∈ su(4)` of `err2TargetH` onto
`err2Subalgebra`. -/
def err2ProjV : LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  (1 / 3 : ℝ) • ⟨err2GenE, err2GenE_mem_su⟩

/-- Underlying matrix of `err2ProjV`. -/
@[simp, grind =]
theorem coe_err2ProjV : err2ProjV.1 = (1 / 3 : ℝ) • err2GenE := by rfl

/-- `err2ProjV` lies in `err2Subalgebra`. -/
theorem err2ProjV_mem_err2Subalgebra : err2ProjV.1 ∈ err2Subalgebra :=
  (mem_err2Subalgebra_iff err2ProjV.1).mpr ⟨1 / 3, rfl⟩

private lemma traceBilinForm_err2GenE_self :
    LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 2)) err2GenE err2GenE = 6 := by
  rw [LieAlgebra.Unitary.traceBilinForm_self_eq_sum_normSq, sum_fin22]
  simp only [sum_fin22, err2GenE_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

private lemma traceBilinForm_err2GenE_err2TargetH :
    LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 2)) err2GenE err2TargetH.1 = 2 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.trace, Complex.re_sum, sum_fin22]
  simp only [Matrix.diag_apply, Matrix.mul_apply, sum_fin22, Matrix.conjTranspose_apply,
    err2GenE_apply, coe_err2TargetH, Matrix.diagonal_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- `err2TargetH - err2ProjV` is Hilbert--Schmidt orthogonal to `err2Subalgebra`. -/
theorem err2ProjV_orthog (W : LieAlgebra.Unitary.su (Fin (2 ^ 2)))
    (hW : W.1 ∈ err2Subalgebra) :
    ⟪W, err2TargetH - err2ProjV⟫_ℝ = 0 := by
  obtain ⟨r, hr⟩ := (mem_err2Subalgebra_iff W.1).mp hW
  rw [su_inner_apply, AddSubgroupClass.coe_sub,
    ← LieAlgebra.Unitary.traceBilinForm_apply (N := Fin (2 ^ 2)), hr, coe_err2ProjV, map_smul,
    LinearMap.smul_apply, map_sub, smul_eq_mul, map_smul, smul_eq_mul,
    traceBilinForm_err2GenE_err2TargetH, traceBilinForm_err2GenE_self]
  ring

/-- Canonical Hilbert--Schmidt projection `projAccessible` of `err2TargetH` onto `err2Subalgebra`
equals `err2ProjV`. -/
theorem projAccessible_err2TargetH :
    projAccessible err2Subalgebra err2Subalgebra_le_su err2TargetH = err2ProjV := by
  rw [projAccessible_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_accessibleSubmodule_iff err2Subalgebra err2Subalgebra_le_su _).mpr
      err2ProjV_mem_err2Subalgebra) ?_
  intro W hW
  rw [real_inner_comm]
  exact err2ProjV_orthog W
    ((mem_accessibleSubmodule_iff err2Subalgebra err2Subalgebra_le_su W).mp hW)

private lemma err2GenE_sq_apply_zero_two : (err2GenE * err2GenE) 0 2 = 1 := by
  rw [Matrix.mul_apply, sum_fin22]; simp [err2GenE_apply]

/-- `err2GenE` satisfies the cubic identity `E^3 = -3 • E`. -/
theorem err2GenE_cube : err2GenE * err2GenE * err2GenE = (-3 : ℝ) • err2GenE := by
  apply Matrix.ext
  refine forall_fin22 (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_)
    (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_) <;>
  · simp only [Matrix.mul_apply, sum_fin22, Matrix.smul_apply, err2GenE_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, show (3 : Fin (2 ^ 2)).val = 3 from rfl, Complex.real_smul]
    norm_num [Complex.ext_iff]

section UnitaryErrorNorm

open scoped Matrix.Norms.Operator

/-- Closed-form Rodrigues curve `1 + (sin(√3 t)/√3) • E + ((1 - cos(√3 t))/3) • E^2`. -/
def rodriguesCurve (t : ℝ) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
    (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) • err2GenE +
    ((1 - Real.cos (Real.sqrt 3 * t)) / 3) • (err2GenE * err2GenE)

/-- Definitional formula for `rodriguesCurve`. -/
theorem rodriguesCurve_def (t : ℝ) :
    rodriguesCurve t =
      (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
        (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) • err2GenE +
        ((1 - Real.cos (Real.sqrt 3 * t)) / 3) • (err2GenE * err2GenE) := by rfl

private lemma err2GenE_mul_rodriguesCurve (t : ℝ) :
    err2GenE * rodriguesCurve t = rodriguesCurve t * err2GenE := by
  simp only [rodriguesCurve_def, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private lemma hasDerivAt_rodriguesCurve (t : ℝ) :
    HasDerivAt rodriguesCurve (rodriguesCurve t * err2GenE) t := by
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsqrt_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h_lin : HasDerivAt (fun s : ℝ => Real.sqrt 3 * s) (Real.sqrt 3) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt 3)
  have h_sin : HasDerivAt (fun s : ℝ => Real.sin (Real.sqrt 3 * s) / Real.sqrt 3)
      (Real.cos (Real.sqrt 3 * t)) t := by
    refine (((Real.hasDerivAt_sin (Real.sqrt 3 * t)).comp t h_lin).div_const
      (Real.sqrt 3)).congr_deriv ?_
    field_simp [hsqrt_ne]
  have h_cos : HasDerivAt (fun s : ℝ => (1 - Real.cos (Real.sqrt 3 * s)) / 3)
      (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (Real.sqrt 3 * t)).comp t h_lin)).div_const 3).congr_deriv ?_
    calc (0 - -Real.sin (Real.sqrt 3 * t) * Real.sqrt 3) / 3
          = (Real.sin (Real.sqrt 3 * t) * Real.sqrt 3) / (Real.sqrt 3 * Real.sqrt 3) := by
            rw [hsqrt_sq]; ring
      _ = Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 := by field_simp [hsqrt_ne]
  refine (((hasDerivAt_const t (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)).add
    (h_sin.smul_const err2GenE)).add
    (h_cos.smul_const (err2GenE * err2GenE))).congr_deriv ?_
  simp only [rodriguesCurve_def, add_mul, Matrix.one_mul, Matrix.smul_mul, err2GenE_cube,
    smul_smul, zero_add]
  have hcoeff : ((1 - Real.cos (Real.sqrt 3 * t)) / 3) * (-3 : ℝ) =
      Real.cos (Real.sqrt 3 * t) - 1 := by ring
  rw [hcoeff, sub_smul, one_smul]; abel

private lemma exp_neg_smul_mul_rodriguesCurve (t : ℝ) :
    NormedSpace.exp ((-t) • err2GenE) * rodriguesCurve t = 1 := by
  let g : ℝ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
    fun s => NormedSpace.exp ((-s) • err2GenE) * rodriguesCurve s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
    have hexp_s : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • err2GenE))
        (-(NormedSpace.exp ((-s) • err2GenE) * err2GenE)) s := by
      have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • err2GenE))
          (NormedSpace.exp ((-s) • err2GenE) * err2GenE) (-s) :=
        hasDerivAt_exp_smul_const err2GenE (-s)
      exact (h1.scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
    refine (hexp_s.mul (hasDerivAt_rodriguesCurve s)).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc, err2GenE_mul_rodriguesCurve, ← Matrix.mul_assoc,
      neg_add_cancel]
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  exact hg_const.trans (by simp [g, rodriguesCurve_def])

/-- Closed-form matrix exponential `exp(t • err2GenE) = rodriguesCurve t` for all `t : ℝ`. -/
theorem exp_smul_err2GenE (t : ℝ) : NormedSpace.exp (t • err2GenE) = rodriguesCurve t := by
  have hcomm : Commute (t • err2GenE) ((-t) • err2GenE) :=
    ((Commute.refl err2GenE).smul_left t).smul_right (-t)
  calc NormedSpace.exp (t • err2GenE)
        = NormedSpace.exp (t • err2GenE) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp (t • err2GenE) *
          (NormedSpace.exp ((-t) • err2GenE) * rodriguesCurve t) := by
          rw [exp_neg_smul_mul_rodriguesCurve t]
    _ = (NormedSpace.exp (t • err2GenE) * NormedSpace.exp ((-t) • err2GenE)) *
          rodriguesCurve t := (Matrix.mul_assoc _ _ _).symm
    _ = NormedSpace.exp (t • err2GenE + (-t) • err2GenE) * rodriguesCurve t := by
          rw [← Matrix.exp_add_of_commute _ _ hcomm]
    _ = rodriguesCurve t := by simp

/-- Diagonal scaling vector `(1, 1/100, (1/100)^2, 1)` defining the similarity conjugation. -/
def simScale : Fin (2 ^ 2) → ℂ := ![1, 1 / 100, (1 / 100) ^ 2, 1]

/-- Invertible diagonal similarity matrix `S = diag(1, 1/100, (1/100)^2, 1)`. -/
def simDiag : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := Matrix.diagonal simScale

private def simDiagInv : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.diagonal fun k => (simScale k)⁻¹

private lemma simScale_ne_zero : ∀ k : Fin (2 ^ 2), simScale k ≠ 0 := by
  refine forall_fin22 ?_ ?_ ?_ ?_ <;> simp [simScale]

private lemma simDiag_mul_simDiagInv : simDiag * simDiagInv = 1 := by
  rw [simDiag, simDiagInv, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (simScale_ne_zero i)]
  · simp [hij]

private lemma simDiagInv_mul_simDiag : simDiagInv * simDiag = 1 := by
  rw [simDiag, simDiagInv, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (simScale_ne_zero i)]
  · simp [hij]

private lemma simDiag_inv_eq : simDiag⁻¹ = simDiagInv :=
  Matrix.inv_eq_right_inv simDiag_mul_simDiagInv

private lemma simDiag_conj_apply (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (i j : Fin (2 ^ 2)) :
    (simDiag * X * simDiag⁻¹) i j = simScale i * X i j * (simScale j)⁻¹ := by
  rw [simDiag_inv_eq, simDiag, simDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Similarity-rescaled `L∞` operator norm `X ↦ ‖S * X * S⁻¹‖_∞` on `4 × 4` complex matrices,
where `S = diag(1, 1/100, (1/100)^2, 1)`. -/
def simNorm (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) : ℝ := ‖simDiag * X * simDiag⁻¹‖

/-- Definitional formula for `simNorm`. -/
theorem simNorm_def (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    simNorm X = ‖simDiag * X * simDiag⁻¹‖ := by rfl

/-- `simNorm` is nonnegative. -/
theorem simNorm_nonneg (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) : 0 ≤ simNorm X :=
  norm_nonneg _

/-- `simNorm X = 0` if and only if `X = 0`. -/
theorem simNorm_eq_zero_iff (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    simNorm X = 0 ↔ X = 0 := by
  rw [simNorm_def, norm_eq_zero]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  calc X = simDiagInv * (simDiag * X * simDiag⁻¹) * simDiag := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc simDiagInv simDiag, simDiagInv_mul_simDiag, Matrix.one_mul,
            simDiag_inv_eq, simDiagInv_mul_simDiag, Matrix.mul_one]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- `simNorm` satisfies the triangle inequality. -/
theorem simNorm_add_le (X Y : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    simNorm (X + Y) ≤ simNorm X + simNorm Y := by
  rw [simNorm_def, simNorm_def, simNorm_def, Matrix.mul_add, Matrix.add_mul]
  exact norm_add_le _ _

/-- `simNorm` is homogeneous under complex scalar multiplication. -/
theorem simNorm_smul (c : ℂ) (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    simNorm (c • X) = ‖c‖ * simNorm X := by
  rw [simNorm_def, simNorm_def, Matrix.mul_smul, Matrix.smul_mul, norm_smul]

/-- `simNorm` sends the identity matrix to `1`. -/
theorem simNorm_one : simNorm 1 = 1 := by
  rw [simNorm_def, Matrix.mul_one, simDiag_inv_eq, simDiag_mul_simDiagInv, norm_one]

/-- `simNorm` is sub-multiplicative under matrix multiplication. -/
theorem simNorm_mul_le (X Y : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    simNorm (X * Y) ≤ simNorm X * simNorm Y := by
  have hmul : simDiag * (X * Y) * simDiag⁻¹ =
      (simDiag * X * simDiag⁻¹) * (simDiag * Y * simDiag⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc simDiag⁻¹ simDiag, simDiag_inv_eq, simDiagInv_mul_simDiag,
      Matrix.one_mul]
  rw [simNorm_def, simNorm_def, simNorm_def, hmul]
  exact Matrix.linfty_opNorm_mul _ _

private lemma norm_simDiag_conj_apply_le_simNorm (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (i j : Fin (2 ^ 2)) :
    ‖simScale i * X i j * (simScale j)⁻¹‖ ≤ simNorm X := by
  rw [← simDiag_conj_apply X i j]
  exact Matrix.norm_apply_le_linfty_opNorm _ i j

/-- `simNorm err2TargetH.1 = 1`. -/
theorem simNorm_err2TargetH : simNorm err2TargetH.1 = 1 := by
  have hconj : simDiag * err2TargetH.1 * simDiag⁻¹ = err2TargetH.1 := by
    ext i j; rw [simDiag_conj_apply]
    by_cases hij : i = j
    · subst hij; rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (simScale_ne_zero i), one_mul]
    · simp [coe_err2TargetH, hij]
  rw [simNorm_def, hconj, coe_err2TargetH, Matrix.linfty_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    refine forall_fin22 ?_ ?_ ?_ ?_ <;> simp
  · simpa using norm_le_pi_norm (![Complex.I, 0, -Complex.I, 0] : Fin (2 ^ 2) → ℂ) 0

private lemma simNorm_le_of_row_sum {X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i : Fin (2 ^ 2), ∑ j : Fin (2 ^ 2), ‖(simDiag * X * simDiag⁻¹) i j‖ ≤ B) :
    simNorm X ≤ B := by
  rw [simNorm_def, Matrix.linfty_opNorm_def, ← NNReal.coe_mk B hB, NNReal.coe_le_coe,
    Finset.sup_le_iff]
  intro i _; rw [← NNReal.coe_le_coe, NNReal.coe_sum]; exact hrow i

private lemma row_sum_le_simNorm (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) (i : Fin (2 ^ 2)) :
    ∑ j : Fin (2 ^ 2), ‖(simDiag * X * simDiag⁻¹) i j‖ ≤ simNorm X := by
  rw [simNorm_def, Matrix.linfty_opNorm_def]
  have hsum : (∑ j : Fin (2 ^ 2), ‖(simDiag * X * simDiag⁻¹) i j‖) =
      ((∑ j : Fin (2 ^ 2), ‖(simDiag * X * simDiag⁻¹) i j‖₊ : NNReal) : ℝ) := by
    simp [NNReal.coe_sum]
  rw [hsum, NNReal.coe_le_coe]
  exact Finset.le_sup
    (f := fun r : Fin (2 ^ 2) => ∑ j : Fin (2 ^ 2), ‖(simDiag * X * simDiag⁻¹) r j‖₊)
    (Finset.mem_univ i)

private def err2DiffConj : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  simDiag * (err2TargetH.1 - err2ProjV.1) * simDiag⁻¹

private lemma err2DiffConj_apply (i j : Fin (2 ^ 2)) :
    err2DiffConj i j = simScale i * (err2TargetH.1 i j - err2ProjV.1 i j) * (simScale j)⁻¹ := by
  rw [err2DiffConj, simDiag_conj_apply, Matrix.sub_apply]

/-- `simNorm (err2TargetH.1 - err2ProjV.1) = 34`. -/
theorem simNorm_err2TargetH_sub_err2ProjV : simNorm (err2TargetH.1 - err2ProjV.1) = 34 := by
  have hs : simScale 0 = 1 ∧ simScale 1 = 1 / 100 ∧ simScale 2 = (1 / 100) ^ 2 ∧
      simScale 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hn00 : ‖err2DiffConj 0 0‖ = 2 / 3 := by
    rw [show err2DiffConj 0 0 = ((2 / 3 : ℝ) : ℂ) * Complex.I by
      simp [err2DiffConj_apply, hs.1, coe_err2TargetH, coe_err2ProjV, Complex.real_smul]; ring,
      norm_ofReal_mul_I]; norm_num
  have hn01 : ‖err2DiffConj 0 1‖ = 100 / 3 := by
    rw [show err2DiffConj 0 1 = ((-100 / 3 : ℝ) : ℂ) by
      simp [err2DiffConj_apply, hs.1, hs.2.1, coe_err2TargetH, coe_err2ProjV, Complex.real_smul]
      ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hn10 : ‖err2DiffConj 1 0‖ = 1 / 300 := by
    rw [show err2DiffConj 1 0 = ((1 / 300 : ℝ) : ℂ) by
      simp [err2DiffConj_apply, hs.1, hs.2.1, coe_err2TargetH, coe_err2ProjV, Complex.real_smul]
      ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hn12 : ‖err2DiffConj 1 2‖ = 100 / 3 := by
    rw [show err2DiffConj 1 2 = ((-100 / 3 : ℝ) : ℂ) by
      simp [err2DiffConj_apply, hs.2.1, hs.2.2.1, coe_err2TargetH, coe_err2ProjV, Complex.real_smul]
      ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hn21 : ‖err2DiffConj 2 1‖ = 1 / 300 := by
    rw [show err2DiffConj 2 1 = ((1 / 300 : ℝ) : ℂ) by
      simp [err2DiffConj_apply, hs.2.1, hs.2.2.1, coe_err2TargetH, coe_err2ProjV, Complex.real_smul]
      ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hn22 : ‖err2DiffConj 2 2‖ = 2 / 3 := by
    rw [show err2DiffConj 2 2 = ((-2 / 3 : ℝ) : ℂ) * Complex.I by
      simp [err2DiffConj_apply, hs.2.2.1, coe_err2TargetH, coe_err2ProjV, Complex.real_smul]; ring,
      norm_ofReal_mul_I]; norm_num
  have hz : err2DiffConj 0 2 = 0 ∧ err2DiffConj 0 3 = 0 ∧ err2DiffConj 1 1 = 0 ∧
      err2DiffConj 1 3 = 0 ∧ err2DiffConj 2 0 = 0 ∧ err2DiffConj 2 3 = 0 := by
    simp [err2DiffConj_apply, coe_err2TargetH, coe_err2ProjV]
  have hrow0 : ∑ j : Fin (2 ^ 2), ‖err2DiffConj 0 j‖ = 34 := by
    rw [sum_fin22, hn00, hn01, hz.1, hz.2.1, norm_zero]; norm_num
  refine le_antisymm (simNorm_le_of_row_sum (by norm_num) ?_) ?_
  · change ∀ i : Fin (2 ^ 2), ∑ j : Fin (2 ^ 2), ‖err2DiffConj i j‖ ≤ 34
    refine forall_fin22 hrow0.le ?_ ?_ ?_
    · rw [sum_fin22, hn10, hz.2.2.1, hn12, hz.2.2.2.1, norm_zero]; norm_num
    · rw [sum_fin22, hz.2.2.2.2.1, hn21, hn22, hz.2.2.2.2.2, norm_zero]; norm_num
    · have hrow3 : ∀ j : Fin (2 ^ 2), err2DiffConj 3 j = 0 := by
        refine forall_fin22 ?_ ?_ ?_ ?_ <;>
          simp [err2DiffConj_apply, hs.2.2.2, coe_err2TargetH, coe_err2ProjV]
      simp [hrow3]
  · have hle : ∑ j : Fin (2 ^ 2), ‖err2DiffConj 0 j‖ ≤ simNorm (err2TargetH.1 - err2ProjV.1) :=
      row_sum_le_simNorm (err2TargetH.1 - err2ProjV.1) 0
    linarith

/-- Sub-multiplicative norm counterexample to arbitrary-norm orthogonal-projection unitary bounds:
in the unital sub-multiplicative matrix norm `simNorm`, for
`V = projAccessible err2Subalgebra err2Subalgebra_le_su err2TargetH`, we have
`simNorm (H - V) * exp (simNorm H) < 102` while `333 < simNorm (exp H - exp V)`, falsifying both
`max(‖H‖, ‖V‖) = ‖H‖` and `‖exp H - exp V‖ ≤ ‖H - V‖ * exp(‖H‖)`. -/
theorem counterexample_unitary_error_bound :
    let V := projAccessible err2Subalgebra err2Subalgebra_le_su err2TargetH
    err2Subalgebra ≤ LieAlgebra.Unitary.su (Fin (2 ^ 2)) ∧
      (∀ X, 0 ≤ simNorm X) ∧
      (∀ X, simNorm X = 0 ↔ X = 0) ∧
      (∀ X Y, simNorm (X + Y) ≤ simNorm X + simNorm Y) ∧
      (∀ (c : ℂ) X, simNorm (c • X) = ‖c‖ * simNorm X) ∧
      simNorm 1 = 1 ∧
      (∀ X Y, simNorm (X * Y) ≤ simNorm X * simNorm Y) ∧
      max (simNorm err2TargetH.1) (simNorm V.1) ≠ simNorm err2TargetH.1 ∧
      simNorm (err2TargetH.1 - V.1) * Real.exp (simNorm err2TargetH.1) < 102 ∧
      333 < simNorm (NormedSpace.exp err2TargetH.1 - NormedSpace.exp V.1) ∧
      ¬ (simNorm (NormedSpace.exp err2TargetH.1 - NormedSpace.exp V.1) ≤
          simNorm (err2TargetH.1 - V.1) * Real.exp (simNorm err2TargetH.1)) := by
  dsimp only; rw [projAccessible_err2TargetH]
  have hV_gt : simNorm err2TargetH.1 < simNorm err2ProjV.1 := by
    have htri : simNorm (err2TargetH.1 - err2ProjV.1) ≤
        simNorm err2TargetH.1 + simNorm (-err2ProjV.1) := by
      simpa only [sub_eq_add_neg] using simNorm_add_le err2TargetH.1 (-err2ProjV.1)
    have hneg : simNorm (-err2ProjV.1) = simNorm err2ProjV.1 := by
      simpa using simNorm_smul (-1 : ℂ) err2ProjV.1
    rw [simNorm_err2TargetH_sub_err2ProjV, simNorm_err2TargetH, hneg] at htri
    rw [simNorm_err2TargetH]; linarith
  have hmax_ne : max (simNorm err2TargetH.1) (simNorm err2ProjV.1) ≠ simNorm err2TargetH.1 := by
    rw [max_eq_right hV_gt.le]; exact hV_gt.ne'
  have hrhs : simNorm (err2TargetH.1 - err2ProjV.1) * Real.exp (simNorm err2TargetH.1) < 102 := by
    rw [simNorm_err2TargetH_sub_err2ProjV, simNorm_err2TargetH]; linarith [Real.exp_one_lt_d9]
  have hexpH_02 : (NormedSpace.exp err2TargetH.1) 0 2 = 0 := by
    rw [coe_err2TargetH, Matrix.exp_diagonal]; simp
  have hexpV_02 : (NormedSpace.exp err2ProjV.1) 0 2 =
      (((1 - Real.cos (Real.sqrt 3 / 3)) / 3 : ℝ) : ℂ) := by
    rw [coe_err2ProjV, exp_smul_err2GenE (1 / 3), rodriguesCurve_def]
    simp only [Matrix.add_apply, Matrix.one_apply, show (0 : Fin (2 ^ 2)) ≠ 2 by decide,
      ↓reduceIte, Matrix.smul_apply, err2GenE_apply, Fin.val_zero, Fin.val_two,
      err2GenE_sq_apply_zero_two, Complex.real_smul]
    push_cast; ring
  have hdiff_02 : simScale 0 * (NormedSpace.exp err2TargetH.1 - NormedSpace.exp err2ProjV.1) 0 2 *
      (simScale 2)⁻¹ = -(((10000 / 3 : ℝ) * (1 - Real.cos (Real.sqrt 3 / 3)) : ℝ) : ℂ) := by
    rw [Matrix.sub_apply, hexpH_02, hexpV_02, show simScale 0 = 1 from rfl,
      show simScale 2 = (1 / 100) ^ 2 from rfl]; push_cast; ring
  have hcos_nonneg : 0 ≤ 1 - Real.cos (Real.sqrt 3 / 3) := sub_nonneg.mpr (Real.cos_le_one _)
  have hnorm_ge : (10000 / 3 : ℝ) * (1 - Real.cos (Real.sqrt 3 / 3)) ≤
      simNorm (NormedSpace.exp err2TargetH.1 - NormedSpace.exp err2ProjV.1) := by
    have hle := norm_simDiag_conj_apply_le_simNorm
      (NormedSpace.exp err2TargetH.1 - NormedSpace.exp err2ProjV.1) 0 2
    rwa [hdiff_02, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  have hsqrt3_lt : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcos_lt : Real.cos (Real.sqrt 3 / 3) < 9 / 10 := by
    have hbound := Real.cos_lt_one_div_sqrt_sq_add_one (x := Real.sqrt 3 / 3)
      (by have := Real.sqrt_nonneg 3; linarith [Real.pi_pos])
      (by linarith [Real.two_le_pi]) (by positivity)
    have hval : 1 / Real.sqrt ((Real.sqrt 3 / 3) ^ 2 + 1) = Real.sqrt 3 / 2 := by
      rw [show (Real.sqrt 3 / 3) ^ 2 + 1 = (2 / Real.sqrt 3) ^ 2 by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
        Real.sqrt_sq (by positivity), one_div_div]
    linarith
  have hlhs : 333 < simNorm (NormedSpace.exp err2TargetH.1 - NormedSpace.exp err2ProjV.1) := by
    linarith
  exact ⟨err2Subalgebra_le_su, simNorm_nonneg, simNorm_eq_zero_iff, simNorm_add_le, simNorm_smul,
    simNorm_one, simNorm_mul_le, hmax_ne, hrhs, hlhs, not_le_of_gt (by linarith)⟩

end UnitaryErrorNorm

/-! ### Section 3: Counterexamples to Proof Steps of Improved Complexity (Theorem 3.27) -/

section ComplexityProofCounterexample

/-- Nonzero traceless skew-Hermitian `2 × 2` generator `w₀ = diag(i, -i) ∈ su(2)`. -/
def pauliZSu2 : LieAlgebra.Unitary.su (Fin (2 ^ 2 - 2 ^ 1)) :=
  ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩

/-- Underlying matrix of `pauliZSu2`. -/
@[simp, grind =]
theorem coe_pauliZSu2 : pauliZSu2.1 = LieAlgebra.Unitary.diagI := by rfl

/-- `pauliZSu2` is nonzero. -/
theorem pauliZSu2_ne_zero : pauliZSu2 ≠ 0 :=
  fun h => LieAlgebra.Unitary.diagI_ne_zero (congrArg Subtype.val h)

/-- Block-diagonal element `w₀ ⊕ w₀ ∈ su(4)` used in Counterexamples 3a and 3c. -/
def err3Vec1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  directSumMatrix (by decide : 1 ≤ 2) LieAlgebra.Unitary.diagI pauliZSu2.1

/-- Block-diagonal element `w₀ ⊕ 0₂ ∈ su(4)` used in Counterexample 3a. -/
def err3Vec2 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  directSumMatrix (by decide : 1 ≤ 2) LieAlgebra.Unitary.diagI 0

/-- `err3Vec1` belongs to `su(4)`. -/
theorem err3Vec1_mem_su : err3Vec1 ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  directSumMatrix_mem_su (by decide : 1 ≤ 2) LieAlgebra.Unitary.diagI_mem_su pauliZSu2.2

/-- `err3Vec2` belongs to `su(4)`. -/
theorem err3Vec2_mem_su : err3Vec2 ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  directSumMatrix_left_mem_su (by decide : 1 ≤ 2) LieAlgebra.Unitary.diagI_mem_su

private lemma err3Vec1_comm_err3Vec2 : ⁅err3Vec1, err3Vec2⁆ = 0 := by
  change err3Vec1 * err3Vec2 - err3Vec2 * err3Vec1 = 0
  rw [err3Vec1, err3Vec2, directSumMatrix_mul, directSumMatrix_mul, Matrix.mul_zero,
    Matrix.zero_mul, sub_self]

/-- 2-dimensional abelian accessible subalgebra `ℋ₁ = span{w₀ ⊕ w₀, w₀ ⊕ 0₂} ≤ su(4)`. -/
def err3Subalgebra1 : LieSubalgebra ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) {err3Vec1, err3Vec2}

/-- `err3Subalgebra1` is a Lie subalgebra of `su(4)`. -/
theorem err3Subalgebra1_le_su : err3Subalgebra1 ≤ LieAlgebra.Unitary.su (Fin (2 ^ 2)) := by
  refine LieSubalgebra.lieSpan_le.mpr ?_
  rintro Y (rfl | rfl); exacts [err3Vec1_mem_su, err3Vec2_mem_su]

/-- Membership in `err3Subalgebra1` characterizes real linear combinations of `err3Vec1` and
`err3Vec2`. -/
theorem mem_err3Subalgebra1_iff (W : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    W ∈ err3Subalgebra1 ↔ ∃ a b : ℝ, W = a • err3Vec1 + b • err3Vec2 :=
  mem_lieSpan_pair_of_commute err3Vec1_comm_err3Vec2 W

/-- First basis vector `v₁ = Cᴴ (w₀ ⊕ w₀) C ∈ su(4)` of `ker M` in Counterexample 3a. -/
def err3Basis1 : LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  (unitaryConjSu codeEncC_mem_unitaryGroup).symm ⟨err3Vec1, err3Vec1_mem_su⟩

/-- Underlying matrix of `err3Basis1`. -/
@[simp, grind =]
theorem coe_err3Basis1 : err3Basis1.1 = codeEncCᴴ * err3Vec1 * codeEncC :=
  unitaryConjSu_symm_apply codeEncC_mem_unitaryGroup ⟨err3Vec1, err3Vec1_mem_su⟩

/-- Second basis vector `v₂ = Cᴴ (w₀ ⊕ 0₂) C ∈ su(4)` of `ker M` in Counterexample 3a. -/
def err3Basis2 : LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  (unitaryConjSu codeEncC_mem_unitaryGroup).symm ⟨err3Vec2, err3Vec2_mem_su⟩

/-- Underlying matrix of `err3Basis2`. -/
@[simp, grind =]
theorem coe_err3Basis2 : err3Basis2.1 = codeEncCᴴ * err3Vec2 * codeEncC :=
  unitaryConjSu_symm_apply codeEncC_mem_unitaryGroup ⟨err3Vec2, err3Vec2_mem_su⟩

private lemma conj_codePermK_of_codeEncC_conj (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    codePermKᴴ * (codeEncCᴴ * X * codeEncC) * codePermK = X := by
  have hl : codePermKᴴ * codeEncCᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, codeEncC_mul_codePermK, Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [codeEncC_mul_codePermK, Matrix.mul_one, ← Matrix.mul_assoc, hl, Matrix.one_mul]

private lemma conj_codePermK_stabilizerInclusion
    (u : LieAlgebra.Unitary.su (Fin (2 ^ 2 - 2 ^ 1))) :
    codePermKᴴ * (stabilizerInclusion (by decide : 1 ≤ 2) codePermK_mem_unitaryGroup u).1 *
        codePermK =
      directSumMatrix (by decide : 1 ≤ 2) 0 u.1 := by
  rw [stabilizerInclusion_apply]
  have hKK : codePermKᴴ * codePermK = 1 := codeEncC_mul_codePermK
  simp only [Matrix.mul_assoc]
  rw [hKK, Matrix.mul_one, ← Matrix.mul_assoc, hKK, Matrix.one_mul]

private lemma codePermK_conj_apply (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (i j : Fin (2 ^ 2)) :
    (codePermK * X * codePermKᴴ) i j = X (codeBasisPerm i) (codeBasisPerm j) := by
  rw [codePermK, Matrix.conjTranspose_permMatrix]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply, Equiv.symm_apply_eq]

private lemma codePermK_conjTranspose_conj_apply (X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (i j : Fin (2 ^ 2)) :
    (codePermKᴴ * X * codePermK) i j = X (codeBasisPerm.symm i) (codeBasisPerm.symm j) := by
  have hiff : ∀ x, (codeBasisPerm x = j) ↔ (x = codeBasisPerm.symm j) :=
    fun x => ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
      fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [codePermK, Matrix.conjTranspose_permMatrix]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply, hiff]

private lemma toBlocks11_ne_zero_of_zero_zero_ne {X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ}
    (h00 : X 0 0 ≠ 0) :
    ((X.reindex (directSumEquiv 2 1 (by decide)).symm
      (directSumEquiv 2 1 (by decide)).symm)).toBlocks₁₁ ≠ 0 := by
  intro hblk
  have h := congrArg (fun B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ => B 0 0) hblk
  simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.zero_apply] at h
  rw [show directSumEquiv 2 1 (by decide) (Sum.inl 0) = (0 : Fin (2 ^ 2)) from dse21_inl 0] at h
  exact h00 h

/-- Basis-inspection counterexample for `ker (M ∘ A)`: `{err3Basis1, err3Basis2}` is a linearly
independent spanning basis of `ker (incompatibilityMap ...)` (`= Cᴴ ℋ₁ C`) such that both basis
vectors have nonzero upper-left `2 × 2` block under both `Kᴴ (·) K` and `K (·) Kᴴ` (and neither
lies in `range A`), yet `err3Basis1 - err3Basis2 = A(pauliZSu2)` with `pauliZSu2 ≠ 0` and
`(M ∘ A)(pauliZSu2) = 0`, so `ker(M ∘ A) ≠ ⊥`. -/
theorem counterexample_basis_inspection_failure :
    let hk : 1 ≤ 2 := by decide
    let e := directSumEquiv 2 1 hk
    let M := incompatibilityMap codeEncC_mem_unitaryGroup err3Subalgebra1 err3Subalgebra1_le_su
    let A := stabilizerInclusion hk codePermK_mem_unitaryGroup
    codeEncC ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ ∧
      IsCodeBasisIsometry hk codePermK ∧
      LinearMap.ker M.toLinearMap = Submodule.span ℝ {err3Basis1, err3Basis2} ∧
      (∀ a b : ℝ, a • err3Basis1 + b • err3Basis2 = 0 → a = 0 ∧ b = 0) ∧
      ((codePermKᴴ * err3Basis1.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 ∧
      ((codePermKᴴ * err3Basis2.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 ∧
      ((codePermK * err3Basis1.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 ∧
      ((codePermK * err3Basis2.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 ∧
      err3Basis1 ∉ Set.range A ∧
      err3Basis2 ∉ Set.range A ∧
      err3Basis1 - err3Basis2 = A pauliZSu2 ∧
      pauliZSu2 ∈ LinearMap.ker (M.comp A).toLinearMap ∧
      LinearMap.ker (M.comp A).toLinearMap ≠ ⊥ := by
  let hk : 1 ≤ 2 := by decide
  let e := directSumEquiv 2 1 hk
  let M := incompatibilityMap codeEncC_mem_unitaryGroup err3Subalgebra1 err3Subalgebra1_le_su
  let A := stabilizerInclusion hk codePermK_mem_unitaryGroup
  dsimp only
  have hnot_range : ∀ v : LieAlgebra.Unitary.su (Fin (2 ^ 2)),
      ((codePermKᴴ * v.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 →
      v ∉ Set.range A := by
    rintro v hblk ⟨u, rfl⟩; apply hblk
    rw [conj_codePermK_stabilizerInclusion, reindex_directSumMatrix21,
      Matrix.toBlocks_fromBlocks₁₁]
  have hp0 : codeBasisPerm 0 = 0 := by decide
  have hb1_inv :
      ((codePermKᴴ * err3Basis1.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 := by
    rw [coe_err3Basis1, conj_codePermK_of_codeEncC_conj]
    refine toBlocks11_ne_zero_of_zero_zero_ne ?_
    rw [err3Vec1, directSumMatrix21_zero_zero]; simp
  have hb2_inv :
      ((codePermKᴴ * err3Basis2.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 := by
    rw [coe_err3Basis2, conj_codePermK_of_codeEncC_conj]
    refine toBlocks11_ne_zero_of_zero_zero_ne ?_
    rw [err3Vec2, directSumMatrix21_zero_zero]; simp
  have hb1_fwd :
      ((codePermK * err3Basis1.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 := by
    refine toBlocks11_ne_zero_of_zero_zero_ne ?_
    rw [codePermK_conj_apply, hp0, coe_err3Basis1, codeEncC, Matrix.conjTranspose_conjTranspose,
      codePermK_conj_apply, hp0, err3Vec1, directSumMatrix21_zero_zero]; simp
  have hb2_fwd :
      ((codePermK * err3Basis2.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₁ ≠ 0 := by
    refine toBlocks11_ne_zero_of_zero_zero_ne ?_
    rw [codePermK_conj_apply, hp0, coe_err3Basis2, codeEncC, Matrix.conjTranspose_conjTranspose,
      codePermK_conj_apply, hp0, err3Vec2, directSumMatrix21_zero_zero]; simp
  have hdiff : err3Basis1 - err3Basis2 = A pauliZSu2 := by
    apply Subtype.ext; rw [AddSubgroupClass.coe_sub]
    rw [coe_err3Basis1, coe_err3Basis2, ← Matrix.sub_mul, ← Matrix.mul_sub, err3Vec1,
      err3Vec2, directSumMatrix_sub, sub_self, sub_zero, stabilizerInclusion_apply,
      codeEncC, Matrix.conjTranspose_conjTranspose]
  have hker_span : LinearMap.ker M.toLinearMap = Submodule.span ℝ {err3Basis1, err3Basis2} := by
    ext v
    rw [mem_ker_incompatibilityMap_iff, mem_err3Subalgebra1_iff, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩; refine ⟨a, b, ?_⟩
      apply (unitaryConjSu codeEncC_mem_unitaryGroup).injective; apply Subtype.ext
      rw [map_add, map_smul, map_smul, err3Basis1, err3Basis2,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      simpa only [AddMemClass.coe_add, SetLike.val_smul, unitaryConjSu_apply] using hab.symm
    · rintro ⟨a, b, rfl⟩; refine ⟨a, b, ?_⟩
      rw [← unitaryConjSu_apply codeEncC_mem_unitaryGroup, map_add, map_smul, map_smul,
        err3Basis1, err3Basis2, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]; rfl
  have hker_pauli : pauliZSu2 ∈ LinearMap.ker (M.comp A).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ← hdiff]
    refine Submodule.sub_mem (LinearMap.ker M.toLinearMap) ?_ ?_ <;>
      (rw [hker_span]; exact Submodule.subset_span (by simp))
  refine ⟨codeEncC_mem_specialUnitaryGroup, codePermK_isCodeBasisIsometry, hker_span, ?_, hb1_inv,
    hb2_inv, hb1_fwd, hb2_fwd, hnot_range _ hb1_inv, hnot_range _ hb2_inv, hdiff, hker_pauli, ?_⟩
  · intro a b hab
    have hmat := congrArg
      (fun w : LieAlgebra.Unitary.su (Fin (2 ^ 2)) => codePermKᴴ * w.1 * codePermK) hab
    simp only [AddMemClass.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, coe_err3Basis1, coe_err3Basis2,
      conj_codePermK_of_codeEncC_conj, Matrix.mul_zero, Matrix.zero_mul] at hmat
    have h22 := congrArg (fun X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ =>
      X (e (Sum.inr s0)) (e (Sum.inr s0))) hmat
    simp only [e, err3Vec1, err3Vec2, Matrix.add_apply, Matrix.smul_apply,
      directSumMatrix_apply_inr_inr, coe_pauliZSu2, LieAlgebra.Unitary.diagI_apply, s0, ↓reduceIte,
      Matrix.zero_apply, smul_zero, add_zero, Complex.real_smul, mul_eq_zero,
      Complex.ofReal_eq_zero] at h22
    have ha : a = 0 := h22.resolve_right Complex.I_ne_zero
    have h00 := congrArg (fun X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ => X 0 0) hmat
    simp only [ha, zero_smul, zero_add, err3Vec2, Matrix.smul_apply, directSumMatrix21_zero_zero,
      LieAlgebra.Unitary.diagI_apply, ↓reduceIte, Matrix.zero_apply, Complex.real_smul,
      mul_eq_zero, Complex.ofReal_eq_zero] at h00
    exact ⟨ha, h00.resolve_right Complex.I_ne_zero⟩
  · intro hbot; rw [hbot, Submodule.mem_bot] at hker_pauli; exact pauliZSu2_ne_zero hker_pauli

private def err3OffDiagMat : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun i j : Fin (2 ^ 2) =>
    match i.val, j.val with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0

private lemma err3OffDiagMat_mem_su : err3OffDiagMat ∈ LieAlgebra.Unitary.su (Fin (2 ^ 2)) := by
  rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
  · apply Matrix.ext
    refine forall_fin22 (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_)
      (forall_fin22 ?_ ?_ ?_ ?_) (forall_fin22 ?_ ?_ ?_ ?_) <;>
      simp [err3OffDiagMat, Matrix.conjTranspose_apply]
  · rw [Matrix.trace, sum_fin22]; simp [err3OffDiagMat]

/-- Nonzero skew-Hermitian traceless element `v_off ∈ su(4)` with entries `1` at `(0, 1)` and `-1`
at `(1, 0)`, whose upper-left `2 × 2` block vanishes after both `Kᴴ (·) K` and `K (·) Kᴴ`. -/
def err3OffDiag : LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  ⟨err3OffDiagMat, err3OffDiagMat_mem_su⟩

/-- Entrywise evaluation of `err3OffDiag.1`. -/
@[simp, grind =]
theorem err3OffDiag_apply (i j : Fin (2 ^ 2)) :
    err3OffDiag.1 i j =
      match i.val, j.val with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0 := by rfl

/-- 1-dimensional accessible subalgebra `ℋ_off = ℝ ∙ (C * err3OffDiag.1 * Cᴴ) ≤ su(4)` whose
`ker M = Cᴴ ℋ_off C` is spanned by `err3OffDiag`. -/
def err3SubalgebraOff : LieSubalgebra ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    {(unitaryConjSu codeEncC_mem_unitaryGroup err3OffDiag).1}

/-- `err3SubalgebraOff` is a Lie subalgebra of `su(4)`. -/
theorem err3SubalgebraOff_le_su : err3SubalgebraOff ≤ LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  LieSubalgebra.lieSpan_le.mpr
    (Set.singleton_subset_iff.mpr (unitaryConjSu codeEncC_mem_unitaryGroup err3OffDiag).2)

/-- Off-diagonal block counterexample for `Set.range (stabilizerInclusion ...)`: `err3OffDiag ≠ 0`
spans `ker (incompatibilityMap ... err3SubalgebraOff ...)` and has vanishing upper-left `2 × 2`
block under both `Kᴴ (·) K` and `K (·) Kᴴ`, yet has nonzero off-diagonal `toBlocks₁₂` in both
conjugations and does not lie in `Set.range (stabilizerInclusion ...)`. -/
theorem counterexample_zero_upper_block_not_in_range :
    let hk : 1 ≤ 2 := by decide
    let e := directSumEquiv 2 1 hk
    let M_off :=
      incompatibilityMap codeEncC_mem_unitaryGroup err3SubalgebraOff err3SubalgebraOff_le_su
    let A := stabilizerInclusion hk codePermK_mem_unitaryGroup
    codeEncC ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ ∧
      IsCodeBasisIsometry hk codePermK ∧
      err3OffDiag ≠ 0 ∧
      LinearMap.ker M_off.toLinearMap = Submodule.span ℝ {err3OffDiag} ∧
      ((codePermKᴴ * err3OffDiag.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ = 0 ∧
      ((codePermK * err3OffDiag.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₁ = 0 ∧
      ((codePermKᴴ * err3OffDiag.1 * codePermK).reindex e.symm e.symm).toBlocks₁₂ ≠ 0 ∧
      ((codePermK * err3OffDiag.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₂ ≠ 0 ∧
      err3OffDiag ∉ Set.range A := by
  let hk : 1 ≤ 2 := by decide
  let e := directSumEquiv 2 1 hk
  let M_off :=
    incompatibilityMap codeEncC_mem_unitaryGroup err3SubalgebraOff err3SubalgebraOff_le_su
  let A := stabilizerInclusion hk codePermK_mem_unitaryGroup
  dsimp only
  have hne : err3OffDiag ≠ 0 := fun h0 => by
    have h01 := congrArg (fun v : LieAlgebra.Unitary.su (Fin (2 ^ 2)) => v.1 0 1) h0; simp at h01
  have hker : LinearMap.ker M_off.toLinearMap = Submodule.span ℝ {err3OffDiag} := by
    ext v
    rw [mem_ker_incompatibilityMap_iff, err3SubalgebraOff, mem_lieSpan_singleton_iff,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩; refine ⟨r, ?_⟩
      apply (unitaryConjSu codeEncC_mem_unitaryGroup).injective; apply Subtype.ext
      rw [map_smul]; simpa only [SetLike.val_smul, unitaryConjSu_apply] using hr.symm
    · rintro ⟨r, rfl⟩
      have h := congrArg Subtype.val
        (map_smul (unitaryConjSu codeEncC_mem_unitaryGroup) r err3OffDiag)
      rw [SetLike.val_smul, unitaryConjSu_apply] at h; exact ⟨r, h⟩
  have hps : codeBasisPerm.symm 0 = 0 ∧ codeBasisPerm.symm 1 = 2 ∧ codeBasisPerm.symm 3 = 1 := by
    decide
  have hp : codeBasisPerm 0 = 0 ∧ codeBasisPerm 1 = 3 ∧ codeBasisPerm 2 = 1 := by decide
  have h11_inv :
      ((codePermKᴴ * err3OffDiag.1 * codePermK).reindex e.symm e.symm).toBlocks₁₁ = 0 := by
    ext i j
    simp only [e, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.zero_apply]
    rw [codePermK_conjTranspose_conj_apply, dse21_inl, dse21_inl]
    revert i j; refine forall_fin21 (forall_fin21 ?_ ?_) (forall_fin21 ?_ ?_) <;>
      simp [hps.1, hps.2.1]
  have h11_fwd :
      ((codePermK * err3OffDiag.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₁ = 0 := by
    ext i j
    simp only [e, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.zero_apply]
    rw [codePermK_conj_apply, dse21_inl, dse21_inl]
    revert i j; refine forall_fin21 (forall_fin21 ?_ ?_) (forall_fin21 ?_ ?_) <;>
      simp [hp.1, hp.2.1]
  have h12_inv :
      ((codePermKᴴ * err3OffDiag.1 * codePermK).reindex e.symm e.symm).toBlocks₁₂ ≠ 0 := by
    intro h0
    have h := congrArg (fun B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ => B 0 s1) h0
    simp only [e, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, codePermK_conjTranspose_conj_apply, dse21_inl, dse21_inr, Matrix.zero_apply]
      at h
    change err3OffDiag.1 (codeBasisPerm.symm 0) (codeBasisPerm.symm 3) = 0 at h
    rw [hps.1, hps.2.2, err3OffDiag_apply] at h; simp at h
  have h12_fwd :
      ((codePermK * err3OffDiag.1 * codePermKᴴ).reindex e.symm e.symm).toBlocks₁₂ ≠ 0 := by
    intro h0
    have h := congrArg (fun B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ => B 0 s0) h0
    simp only [e, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, codePermK_conj_apply, dse21_inl, dse21_inr, Matrix.zero_apply] at h
    change err3OffDiag.1 (codeBasisPerm 0) (codeBasisPerm 2) = 0 at h
    rw [hp.1, hp.2.2, err3OffDiag_apply] at h; simp at h
  refine ⟨codeEncC_mem_specialUnitaryGroup, codePermK_isCodeBasisIsometry, hne, hker, h11_inv,
    h11_fwd, h12_inv, h12_fwd, ?_⟩
  rintro ⟨u, hu⟩; apply h12_inv
  rw [← hu, conj_codePermK_stabilizerInclusion, reindex_directSumMatrix21,
    Matrix.toBlocks_fromBlocks₁₂]

/-- 1-dimensional accessible subalgebra `ℋ₂ = ℝ ∙ (w₀ ⊕ w₀) ≤ su(4)`. -/
def err3Subalgebra2 : LieSubalgebra ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) {err3Vec1}

/-- `err3Subalgebra2` is a Lie subalgebra of `su(4)`. -/
theorem err3Subalgebra2_le_su : err3Subalgebra2 ≤ LieAlgebra.Unitary.su (Fin (2 ^ 2)) :=
  LieSubalgebra.lieSpan_le.mpr (Set.singleton_subset_iff.mpr err3Vec1_mem_su)

/-- Membership in `err3Subalgebra2` characterizes real scalar multiples of `err3Vec1`. -/
theorem mem_err3Subalgebra2_iff (W : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    W ∈ err3Subalgebra2 ↔ ∃ r : ℝ, W = r • err3Vec1 :=
  mem_lieSpan_singleton_iff err3Vec1 W

private lemma norm_sq_pauliZSu2 : ‖pauliZSu2‖ ^ 2 = 2 := by
  rw [norm_su_sq_eq_sum_normSq, sum_fin22_sub]
  simp only [sum_fin22_sub, coe_pauliZSu2, LieAlgebra.Unitary.diagI_apply, s0, s1]; norm_num

private lemma traceBilinForm_diagI_fin21 :
    LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 1))
      LieAlgebra.Unitary.diagI LieAlgebra.Unitary.diagI = 2 := by
  rw [LieAlgebra.Unitary.traceBilinForm_self_eq_sum_normSq, sum_fin21]
  simp only [sum_fin21, LieAlgebra.Unitary.diagI_apply]; norm_num

private lemma traceBilinForm_pauliZSu2_self :
    LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 2 - 2 ^ 1)) pauliZSu2.1 pauliZSu2.1 = 2 := by
  rw [LieAlgebra.Unitary.traceBilinForm_self_eq_sum_normSq, sum_fin22_sub]
  simp only [sum_fin22_sub, coe_pauliZSu2, LieAlgebra.Unitary.diagI_apply, s0, s1]; norm_num

private lemma traceBilinForm_directSumMatrix21
    (A₁ A₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (D₁ D₂ : Matrix (Fin (2 ^ 2 - 2 ^ 1)) (Fin (2 ^ 2 - 2 ^ 1)) ℂ) :
    LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 2))
        (directSumMatrix (by decide : 1 ≤ 2) A₁ D₁)
        (directSumMatrix (by decide : 1 ≤ 2) A₂ D₂) =
      LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 1)) A₁ A₂ +
        LieAlgebra.Unitary.traceBilinForm (Fin (2 ^ 2 - 2 ^ 1)) D₁ D₂ := by
  simp only [LieAlgebra.Unitary.traceBilinForm_apply, directSumMatrix_conjTranspose,
    directSumMatrix_mul, directSumMatrix_trace, Complex.add_re]

/-- Non-isometry counterexample for `M ∘ A` on `(ker(M ∘ A))ᗮ`: for `ℋ₂ = ℝ ∙ (w₀ ⊕ w₀) ≤ su(4)`,
`ker(M ∘ A) = ⊥` (so `pauliZSu2 ∈ (ker(M ∘ A))ᗮ`), yet
`‖(M ∘ A)(pauliZSu2)‖ ^ 2 = (1 / 2) * ‖pauliZSu2‖ ^ 2` and
`(M ∘ A)† ((M ∘ A)(pauliZSu2)) ≠ pauliZSu2`, falsifying `(M ∘ A)ᴴ (M ∘ A) = I`. -/
theorem counterexample_residual_not_isometry :
    let hk : 1 ≤ 2 := by decide
    let M₂ := incompatibilityMap codeEncC_mem_unitaryGroup err3Subalgebra2 err3Subalgebra2_le_su
    let A := stabilizerInclusion hk codePermK_mem_unitaryGroup
    let MA := M₂.comp A
    codeEncC ∈ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ ∧
      IsCodeBasisIsometry hk codePermK ∧
      LinearMap.ker MA.toLinearMap = ⊥ ∧
      pauliZSu2 ∈ (LinearMap.ker MA.toLinearMap)ᗮ ∧
      pauliZSu2 ≠ 0 ∧
      (MA pauliZSu2).1 =
        (1 / 2 : ℝ) • directSumMatrix hk LieAlgebra.Unitary.diagI (-pauliZSu2.1) ∧
      ‖MA pauliZSu2‖ ^ 2 = (1 / 2 : ℝ) * ‖pauliZSu2‖ ^ 2 ∧
      ‖MA pauliZSu2‖ ^ 2 ≠ ‖pauliZSu2‖ ^ 2 ∧
      ContinuousLinearMap.adjoint MA (MA pauliZSu2) ≠ pauliZSu2 := by
  let hk : 1 ≤ 2 := by decide
  let M₂ := incompatibilityMap codeEncC_mem_unitaryGroup err3Subalgebra2 err3Subalgebra2_le_su
  let A := stabilizerInclusion hk codePermK_mem_unitaryGroup
  let MA := M₂.comp A
  dsimp only
  have hconjA : ∀ u : LieAlgebra.Unitary.su (Fin (2 ^ 2 - 2 ^ 1)),
      unitaryConjSu codeEncC_mem_unitaryGroup (A u) =
        ⟨directSumMatrix hk 0 u.1, directSumMatrix_right_mem_su hk u.2⟩ := fun u => by
    apply Subtype.ext
    rw [coe_unitaryConjSu_stabilizerInclusion, stabilizerEmbed_codeEncC_codePermK]
  have hker : LinearMap.ker MA.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hc : codeEncC * (A u).1 * codeEncCᴴ = directSumMatrix hk 0 u.1 := by
      rw [← unitaryConjSu_apply codeEncC_mem_unitaryGroup (A u), hconjA u]
    obtain ⟨r, hr⟩ := (mem_err3Subalgebra2_iff _).mp
      (hc ▸ (mem_ker_incompatibilityMap_iff _ _ _ _).mp hu)
    rw [err3Vec1, directSumMatrix_real_smul] at hr
    obtain ⟨h11, h22⟩ := (directSumMatrix_eq_iff hk _ _ _ _).mp hr
    have hr0 : r = 0 := (smul_eq_zero.mp h11.symm).resolve_right LieAlgebra.Unitary.diagI_ne_zero
    rw [hr0, zero_smul] at h22; exact Subtype.ext h22
  have horth : pauliZSu2 ∈ (LinearMap.ker MA.toLinearMap)ᗮ := by
    rw [hker, Submodule.mem_orthogonal]; intro x hx
    rw [Submodule.mem_bot] at hx; rw [hx, inner_zero_left]
  have hproj : projAccessible err3Subalgebra2 err3Subalgebra2_le_su
      ⟨directSumMatrix hk 0 pauliZSu2.1, directSumMatrix_right_mem_su hk pauliZSu2.2⟩ =
      ⟨(1 / 2 : ℝ) • err3Vec1,
        err3Subalgebra2_le_su ((mem_err3Subalgebra2_iff _).mpr ⟨1 / 2, rfl⟩)⟩ := by
    rw [projAccessible_def]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((mem_accessibleSubmodule_iff err3Subalgebra2 err3Subalgebra2_le_su _).mpr
        ((mem_err3Subalgebra2_iff _).mpr ⟨1 / 2, rfl⟩)) fun W hW => ?_
    obtain ⟨r, hr⟩ := (mem_err3Subalgebra2_iff W.1).mp
      ((mem_accessibleSubmodule_iff err3Subalgebra2 err3Subalgebra2_le_su W).mp hW)
    rw [real_inner_comm, su_inner_apply, AddSubgroupClass.coe_sub,
      ← LieAlgebra.Unitary.traceBilinForm_apply (N := Fin (2 ^ 2)), hr]
    dsimp only; rw [err3Vec1]
    simp only [map_smul, LinearMap.smul_apply, map_sub, smul_eq_mul,
      traceBilinForm_directSumMatrix21, map_zero, zero_add, traceBilinForm_diagI_fin21,
      traceBilinForm_pauliZSu2_self]; ring
  have hMA : (MA pauliZSu2).1 =
      (1 / 2 : ℝ) • directSumMatrix hk LieAlgebra.Unitary.diagI (-pauliZSu2.1) := by
    change (M₂ (A pauliZSu2)).1 = _
    rw [incompatibilityMap_apply, hconjA pauliZSu2, hproj, AddSubgroupClass.coe_sub]
    change (1 / 2 : ℝ) • err3Vec1 - directSumMatrix hk 0 pauliZSu2.1 = _
    rw [err3Vec1, directSumMatrix_real_smul, directSumMatrix_sub, directSumMatrix_real_smul]
    congr 1; · exact sub_zero _
    · ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul]
      push_cast; ring
  have hnorm_MA : ‖MA pauliZSu2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, su_inner_apply,
      ← LieAlgebra.Unitary.traceBilinForm_apply (N := Fin (2 ^ 2)), hMA]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, traceBilinForm_directSumMatrix21,
      map_neg, LinearMap.neg_apply, neg_neg, traceBilinForm_diagI_fin21,
      traceBilinForm_pauliZSu2_self]; norm_num
  have hadj_ne : ContinuousLinearMap.adjoint MA (MA pauliZSu2) ≠ pauliZSu2 := fun hadj => by
    have h1 : ⟪ContinuousLinearMap.adjoint MA (MA pauliZSu2), pauliZSu2⟫_ℝ =
        ⟪pauliZSu2, pauliZSu2⟫_ℝ := by rw [hadj]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hnorm_MA, norm_sq_pauliZSu2] at h1
    norm_num at h1
  refine ⟨codeEncC_mem_specialUnitaryGroup, codePermK_isCodeBasisIsometry, hker, horth,
    pauliZSu2_ne_zero, hMA, ?_, ?_, hadj_ne⟩ <;>
    (rw [hnorm_MA, norm_sq_pauliZSu2]; norm_num)

end ComplexityProofCounterexample

end Papers.arxiv_2604_25042

end
