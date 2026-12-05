module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2609_17742.CyclotomicLimit
public import Papers.arxiv_2609_17742.MultConnection
public import Papers.arxiv_2609_17742.VermaRMatrix
public import Papers.arxiv_2609_17742.WeightFunction
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.HighestWeight.Weight.Verma

/-!
# Classical Gaudin Setup and Semiclassical Asymptotics (Appendix A.1, A.2, A.4)

Formalizes the algebraic setup and semiclassical `R`-matrix asymptotics of Appendix A of
Tarasov--Varchenko (`arXiv:2609.17742v2`) under standard Lean axioms:

1. Classical `sl_2(ℂ)` Verma modules `ClassicalVerma Λ` on canonical `TauCeti.VermaModule`
   carriers, basis `classicalVermaBasis`, tensor products `ClassicalVermaTensor`, weight
   subspaces `ClassicalWeightSpace` (Appendix A.1, L2143--2165), and coordinate transport to
   `WeightIdx n r → ℂ` (Appendix A.4, L2274--2300).
2. The classical trigonometric `r`-matrix `classicalRMatrix` (Appendix A.2, L2172--2173), its
   matrix entries `classicalRMatrixEntry`, skew-symmetry, tensor-slot embedding
   `classicalRMatrixOnTensor` / `classicalRMatrixOnWeight`, and the semiclassical expansion
   `R_{Λ₁, Λ₂}(z; 1 - ε) = 1 + 2 ε Ω_{Λ₁, Λ₂}(z) + O(ε^2)` entrywise
   (`hasDerivAt_rMatrixEntry_one_sub`) and on weight subspaces
   (`hasDerivAt_rMatrixOnWeightCLM_one_sub`, Appendix A.4, L2281--2291).
-/

namespace Papers.arxiv_2609_17742

public section

open Filter TensorProduct
open scoped BigOperators Topology

/-! ### Part 1: Classical `sl_2` Verma Modules and Weight Subspaces (Appendix A.1, L2143--2165) -/

/-- Standard raising generator `e = E_{01}` of `sl (Fin 2) ℂ`. -/
noncomputable def sl2E : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := TauCeti.slFinTwoBasis ℂ 0

/-- Standard lowering generator `f = E_{10}` of `sl (Fin 2) ℂ`. -/
noncomputable def sl2F : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := TauCeti.slFinTwoBasis ℂ 1

/-- Standard Cartan generator `h = E_{00} - E_{11}` of `sl (Fin 2) ℂ`. -/
noncomputable def sl2H : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := TauCeti.slFinTwoBasis ℂ 2

theorem sl2E_def : sl2E = TauCeti.slFinTwoBasis ℂ 0 := by rfl
theorem sl2F_def : sl2F = TauCeti.slFinTwoBasis ℂ 1 := by rfl
theorem sl2H_def : sl2H = TauCeti.slFinTwoBasis ℂ 2 := by rfl

theorem lie_sl2E_sl2F : ⁅sl2E, sl2F⁆ = sl2H := TauCeti.lie_slFinTwoBasis_zero_one ℂ
theorem lie_sl2H_sl2E : ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E := TauCeti.lie_slFinTwoBasis_two_zero ℂ
theorem lie_sl2H_sl2F : ⁅sl2H, sl2F⁆ = -((2 : ℂ) • sl2F) := TauCeti.lie_slFinTwoBasis_two_one ℂ

/-- Classical `sl_2(ℂ)` Verma module `M_Λ` on the canonical `TauCeti.VermaModule` carrier. -/
abbrev ClassicalVerma (Λ : ℂ) : Type :=
  TauCeti.VermaModule (TauCeti.slTwoPositiveBase ℂ) (TauCeti.slTwoWeight Λ)

/-- Basis vector `f^r v_Λ` of the classical `sl_2(ℂ)` Verma module `ClassicalVerma Λ`. -/
noncomputable def classicalVermaVec (Λ : ℂ) (r : ℕ) : ClassicalVerma Λ :=
  ((LieModule.toEnd ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (ClassicalVerma Λ) sl2F) ^ r)
    (TauCeti.vermaGenerator (TauCeti.slTwoPositiveBase ℂ) (TauCeti.slTwoWeight Λ))

theorem classicalVermaVec_def (Λ : ℂ) (r : ℕ) :
    classicalVermaVec Λ r =
      ((LieModule.toEnd ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (ClassicalVerma Λ) sl2F) ^ r)
        (TauCeti.vermaGenerator (TauCeti.slTwoPositiveBase ℂ) (TauCeti.slTwoWeight Λ)) := by rfl

theorem classicalVermaVec_zero (Λ : ℂ) :
    classicalVermaVec Λ 0 =
      TauCeti.vermaGenerator (TauCeti.slTwoPositiveBase ℂ) (TauCeti.slTwoWeight Λ) := by
  simp [classicalVermaVec]

/-- Lowering action `f · (f^r v_Λ) = f^{r+1} v_Λ`. -/
@[simp]
theorem sl2F_act_vec (Λ : ℂ) (r : ℕ) :
    ⁅sl2F, classicalVermaVec Λ r⁆ = classicalVermaVec Λ (r + 1) := by
  rw [classicalVermaVec, classicalVermaVec, pow_succ', mul_apply_eq_comp,
    LieModule.toEnd_apply_apply]

/-- Cartan action `h · (f^r v_Λ) = (Λ - 2r) f^r v_Λ`. -/
@[simp]
theorem sl2H_act_vec (Λ : ℂ) (r : ℕ) :
    ⁅sl2H, classicalVermaVec Λ r⁆ = (Λ - 2 * (r : ℂ)) • classicalVermaVec Λ r := by
  induction r with
  | zero =>
    have hh : sl2H = (TauCeti.slTwoCartanGenerator ℂ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
      rw [sl2H, TauCeti.slFinTwoBasis_two, TauCeti.coe_slTwoCartanGenerator]
    rw [classicalVermaVec_zero, hh, TauCeti.lie_vermaGenerator_eq_smul,
      TauCeti.slTwoWeight_slTwoCartanGenerator]; simp
  | succ r ih =>
    rw [← sl2F_act_vec, leibniz_lie, lie_sl2H_sl2F, ih, neg_lie, smul_lie, lie_smul,
      sl2F_act_vec, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring

private theorem sl2E_mem_posNil :
    sl2E ∈ TauCeti.positiveNilradical (TauCeti.slTwoDiagonalCartan ℂ)
      (TauCeti.slTwoPositiveBase ℂ) := by
  have hpos : TauCeti.slTwoRootIndex ℂ ∈
      TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℂ))
        (TauCeti.slTwoPositiveBase ℂ) :=
    TauCeti.support_subset_posRoots _ _ TauCeti.slTwoRootIndex_mem_support
  refine TauCeti.mem_positiveNilradical_of_mem_rootSpace _ _ hpos ?_
  rw [sl2E, TauCeti.slFinTwoBasis_zero, TauCeti.coe_slTwoRootIndex]
  exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1

private theorem sl2F_mem_negNil :
    sl2F ∈ TauCeti.negativeNilradical (TauCeti.slTwoDiagonalCartan ℂ)
      (TauCeti.slTwoPositiveBase ℂ) := by
  let α := TauCeti.slTwoRootIndex ℂ
  let R := LieAlgebra.IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℂ)
  have hpos : α ∈ TauCeti.posRoots R (TauCeti.slTwoPositiveBase ℂ) :=
    TauCeti.support_subset_posRoots _ _ TauCeti.slTwoRootIndex_mem_support
  let β := R.reflectionPerm α α
  have hneg : β ∈ TauCeti.negRoots R (TauCeti.slTwoPositiveBase ℂ) :=
    (TauCeti.mem_posRoots_or_mem_negRoots R (TauCeti.slTwoPositiveBase ℂ) β).resolve_left
      (TauCeti.reflectionPerm_self_notMem_posRoots R (TauCeti.slTwoPositiveBase ℂ) hpos)
  have hβ : ((β : LieSubalgebra.root (H := TauCeti.slTwoDiagonalCartan ℂ)) :
        TauCeti.slTwoDiagonalCartan ℂ → ℂ) = (-TauCeti.slTwoRoot ℂ : _ → ℂ) := by
    have hlin : ((β : LieModule.Weight ℂ (TauCeti.slTwoDiagonalCartan ℂ)
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).toLinear) =
        (-(TauCeti.slTwoRoot ℂ)).toLinear := by
      have h1 := R.root_reflectionPerm α α
      rw [RootPairing.reflection_apply_self, LieAlgebra.IsKilling.rootSystem_root_apply,
        LieAlgebra.IsKilling.rootSystem_root_apply, TauCeti.coe_slTwoRootIndex] at h1
      rw [h1, LieModule.Weight.toLinear_neg]
    ext x; exact congrArg (fun φ : Module.Dual ℂ _ ↦ φ x) hlin
  refine TauCeti.mem_negativeNilradical_of_mem_rootSpace _ _ hneg ?_
  rw [hβ, sl2F, TauCeti.slFinTwoBasis_one]
  exact TauCeti.single_one_zero_mem_rootSpace_neg_slTwoRoot 1

/-- Raising action on the highest-weight vector: `e · v_Λ = 0`. -/
@[simp]
theorem sl2E_act_vec_zero (Λ : ℂ) : ⁅sl2E, classicalVermaVec Λ 0⁆ = 0 := by
  rw [classicalVermaVec_zero]
  exact TauCeti.lie_vermaGenerator_eq_zero_of_mem_positiveNilradical _ _ sl2E_mem_posNil

/-- Raising action on lowered basis vectors: `e · (f^{r+1} v_Λ) = (r + 1)(Λ - r) f^r v_Λ`. -/
@[simp]
theorem sl2E_act_vec_succ (Λ : ℂ) (r : ℕ) :
    ⁅sl2E, classicalVermaVec Λ (r + 1)⁆ =
      ((r + 1 : ℂ) * (Λ - (r : ℂ))) • classicalVermaVec Λ r := by
  induction r with
  | zero =>
    rw [← sl2F_act_vec, leibniz_lie, lie_sl2E_sl2F, sl2E_act_vec_zero, lie_zero, add_zero,
      sl2H_act_vec]; congr 1; simp
  | succ r ih =>
    rw [← sl2F_act_vec, leibniz_lie, lie_sl2E_sl2F, ih, sl2H_act_vec, lie_smul, sl2F_act_vec,
      ← add_smul]; congr 1; push_cast; ring

private noncomputable def sl2NegNilBasis :
    Module.Basis Unit ℂ
      (TauCeti.negativeNilradical (TauCeti.slTwoDiagonalCartan ℂ)
        (TauCeti.slTwoPositiveBase ℂ)) := by
  classical
  let v : TauCeti.negativeNilradical (TauCeti.slTwoDiagonalCartan ℂ)
      (TauCeti.slTwoPositiveBase ℂ) := ⟨sl2F, sl2F_mem_negNil⟩
  have hv0 : v ≠ 0 := fun h ↦ by
    have h1 : sl2F.val 1 0 = 0 := congrArg (fun x ↦ x.val.val 1 0) h
    rw [sl2F, TauCeti.slFinTwoBasis_one] at h1; simp at h1
  have hli : LinearIndependent ℂ (fun _ : Unit ↦ v) :=
    Fintype.linearIndependent_iff.mpr fun g hg ⟨⟩ ↦ by simpa [hv0] using hg
  have hcard : Fintype.card
      (TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℂ))
        (TauCeti.slTwoPositiveBase ℂ)) = 1 := by
    rw [show Fintype.card _ = (TauCeti.posRootsFinset
        (LieAlgebra.IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℂ))
        (TauCeti.slTwoPositiveBase ℂ)).card by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
        (TauCeti.mem_posRootsFinset ..).symm),
      TauCeti.posRootsFinset_slTwoPositiveBase (K := ℂ), Finset.card_singleton]
  have hB := TauCeti.negativeNilradicalBasis
    (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoPositiveBase ℂ)
  have : FiniteDimensional ℂ (TauCeti.negativeNilradical (TauCeti.slTwoDiagonalCartan ℂ)
      (TauCeti.slTwoPositiveBase ℂ)) := Module.Finite.of_basis hB
  have hspan : Submodule.span ℂ (Set.range (fun _ : Unit ↦ v)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_punit, Module.finrank_eq_card_basis hB, hcard])
  exact Module.Basis.mk hli hspan.ge

private noncomputable def unitFinsuppEquivNat : (Unit →₀ ℕ) ≃ ℕ where
  toFun g := g ()
  invFun r := Finsupp.single () r
  left_inv g := Finsupp.ext fun u ↦ by cases u; simp
  right_inv r := by simp

/-- Canonical `ℕ`-indexed basis `(f^r v_Λ)` of `ClassicalVerma Λ`. -/
noncomputable def classicalVermaBasis (Λ : ℂ) : Module.Basis ℕ ℂ (ClassicalVerma Λ) :=
  (TauCeti.vermaBasis (TauCeti.slTwoPositiveBase ℂ) (TauCeti.slTwoWeight Λ)
    sl2NegNilBasis).reindex unitFinsuppEquivNat

@[simp]
theorem classicalVermaBasis_apply (Λ : ℂ) (r : ℕ) :
    classicalVermaBasis Λ r = classicalVermaVec Λ r := by
  rw [classicalVermaBasis, Module.Basis.reindex_apply, TauCeti.vermaBasis_apply,
    Module.Basis.pbwBasis_apply, TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def]
  have hsort : ((unitFinsuppEquivNat.symm r).toMultiset.sort (· ≤ ·)) = List.replicate r () := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, fun a _ ↦ Subsingleton.elim a ()⟩
    rw [Multiset.length_sort]; simp [unitFinsuppEquivNat]
  rw [hsort, List.map_replicate, List.map_replicate, List.prod_replicate, map_pow,
    TauCeti.UniversalEnvelopingAlgebra.map_ι, classicalVermaVec]
  have hv : (sl2NegNilBasis () : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) = sl2F := by
    simp [sl2NegNilBasis]
  rw [LieSubalgebra.coe_incl, hv]
  clear hsort
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_smul, TauCeti.vermaModule_ι_smul, ih, mul_apply_eq_comp,
      LieModule.toEnd_apply_apply]

/-- Linear independence of the Verma basis vectors `f^r v_Λ`. -/
theorem classicalVermaVec_linearIndependent (Λ : ℂ) :
    LinearIndependent ℂ (classicalVermaVec Λ) := by
  rw [show classicalVermaVec Λ = ⇑(classicalVermaBasis Λ) from
    funext fun r ↦ (classicalVermaBasis_apply Λ r).symm]
  exact (classicalVermaBasis Λ).linearIndependent

/-- Binary tensor product `M_{Λ₁} ⊗ M_{Λ₂}` of classical `sl_2` Verma modules. -/
abbrev ClassicalVermaPair (Λ₁ Λ₂ : ℂ) : Type := ClassicalVerma Λ₁ ⊗[ℂ] ClassicalVerma Λ₂

/-- Canonical `ℕ × ℕ`-indexed basis of `M_{Λ₁} ⊗ M_{Λ₂}`. -/
noncomputable def classicalVermaPairBasis (Λ₁ Λ₂ : ℂ) :
    Module.Basis (ℕ × ℕ) ℂ (ClassicalVermaPair Λ₁ Λ₂) :=
  (classicalVermaBasis Λ₁).tensorProduct (classicalVermaBasis Λ₂)

@[simp]
theorem classicalVermaPairBasis_apply (Λ₁ Λ₂ : ℂ) (a b : ℕ) :
    classicalVermaPairBasis Λ₁ Λ₂ (a, b) =
      classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b := by
  simp [classicalVermaPairBasis, Module.Basis.tensorProduct_apply]

/-- The `n`-fold tensor product `⨂_{j=1}^n M_{Λ_j}` of classical `sl_2` Verma modules. -/
abbrev ClassicalVermaTensor {n : ℕ} (Λ : Fin n → ℂ) : Type :=
  ⨂[ℂ] j : Fin n, ClassicalVerma (Λ j)

/-- Pure-tensor basis vector `f^{r_1} v_{Λ_1} ⊗ ⋯ ⊗ f^{r_n} v_{Λ_n}` in `ClassicalVermaTensor`. -/
noncomputable def classicalVermaTensorVec {n : ℕ} (Λ : Fin n → ℂ) (rv : Fin n → ℕ) :
    ClassicalVermaTensor Λ :=
  PiTensorProduct.tprod ℂ (fun j ↦ classicalVermaVec (Λ j) (rv j))

/-- Canonical basis of `ClassicalVermaTensor Λ` indexed by `Fin n → ℕ`. -/
noncomputable def classicalVermaTensorBasis {n : ℕ} (Λ : Fin n → ℂ) :
    Module.Basis (Fin n → ℕ) ℂ (ClassicalVermaTensor Λ) :=
  Basis.piTensorProduct (fun j ↦ classicalVermaBasis (Λ j))

@[simp]
theorem classicalVermaTensorBasis_apply {n : ℕ} (Λ : Fin n → ℂ) (rv : Fin n → ℕ) :
    classicalVermaTensorBasis Λ rv = classicalVermaTensorVec Λ rv := by
  simp [classicalVermaTensorBasis, classicalVermaTensorVec, Basis.piTensorProduct_apply]

theorem classicalVermaTensorVec_linearIndependent {n : ℕ} (Λ : Fin n → ℂ) :
    LinearIndependent ℂ (classicalVermaTensorVec Λ) := by
  rw [show classicalVermaTensorVec Λ = ⇑(classicalVermaTensorBasis Λ) from
    funext fun rv ↦ (classicalVermaTensorBasis_apply Λ rv).symm]
  exact (classicalVermaTensorBasis Λ).linearIndependent

/-- Classical weight subspace `V = (⨂ M_{Λ_j})[∑ Λ_j - 2r]` (Appendix A.1, L2157--2165). -/
noncomputable def ClassicalWeightSpace {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) :
    Submodule ℂ (ClassicalVermaTensor Λ) :=
  Submodule.span ℂ (Set.range fun idx : WeightIdx n r ↦ classicalVermaTensorVec Λ idx.1)

theorem ClassicalWeightSpace_def {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) :
    ClassicalWeightSpace Λ r =
      Submodule.span ℂ (Set.range fun idx : WeightIdx n r ↦ classicalVermaTensorVec Λ idx.1) := by
  rfl

theorem classicalVermaTensorVec_mem_weightSpace {n r : ℕ} {Λ : Fin n → ℂ} {rv : Fin n → ℕ}
    (hr : ∑ j, rv j = r) : classicalVermaTensorVec Λ rv ∈ ClassicalWeightSpace Λ r := by
  rw [ClassicalWeightSpace_def]; exact Submodule.subset_span ⟨⟨rv, hr⟩, rfl⟩

/-- Canonical basis of `ClassicalWeightSpace Λ r` indexed by `WeightIdx n r`. -/
noncomputable def classicalWeightSpaceBasis {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) :
    Module.Basis (WeightIdx n r) ℂ (ClassicalWeightSpace Λ r) :=
  (Module.Basis.span
    ((classicalVermaTensorVec_linearIndependent Λ).comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (ClassicalWeightSpace_def Λ r).symm)

@[simp]
theorem classicalWeightSpaceBasis_apply {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) (idx : WeightIdx n r) :
    (classicalWeightSpaceBasis Λ r idx : ClassicalVermaTensor Λ) =
      classicalVermaTensorVec Λ idx.1 := by simp [classicalWeightSpaceBasis]

/-- Canonical basis identification `WeightSpace q μ r ≃ₗ[ℂ] ClassicalWeightSpace Λ r`
identifying `f^{\vec r}` with `\mathbf{f}^{\vec r}` (Appendix A.4, L2274--2278). -/
noncomputable def weightSpaceEquivClassical {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (Λ : Fin n → ℂ) (r : ℕ) :
    WeightSpace q μ r ≃ₗ[ℂ] ClassicalWeightSpace Λ r :=
  (weightSpaceBasis hq hμ r).equiv (classicalWeightSpaceBasis Λ r) (Equiv.refl _)

@[simp]
theorem weightSpaceEquivClassical_basis {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (Λ : Fin n → ℂ) (r : ℕ) (idx : WeightIdx n r) :
    weightSpaceEquivClassical hq hμ Λ r (weightSpaceBasis hq hμ r idx) =
      classicalWeightSpaceBasis Λ r idx := by simp [weightSpaceEquivClassical]

/-- Coordinate equivalence `ClassicalWeightSpace Λ r ≃ₗ[ℂ] (WeightIdx n r → ℂ)`. -/
noncomputable def classicalWeightCoordEquiv {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) :
    ClassicalWeightSpace Λ r ≃ₗ[ℂ] (WeightIdx n r → ℂ) :=
  (classicalWeightSpaceBasis Λ r).equivFun

/-- Coordinate equivalence `WeightSpace q μ r ≃ₗ[ℂ] (WeightIdx n r → ℂ)`. -/
noncomputable def quantumWeightCoordEquiv {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) :
    WeightSpace q μ r ≃ₗ[ℂ] (WeightIdx n r → ℂ) :=
  (weightSpaceBasis hq hμ r).equivFun

@[simp]
theorem classicalWeightCoordEquiv_basis {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) (idx : WeightIdx n r) :
    classicalWeightCoordEquiv Λ r (classicalWeightSpaceBasis Λ r idx) = Pi.single idx 1 := by
  ext idx'; simp [classicalWeightCoordEquiv, Pi.single_apply, eq_comm]

@[simp]
theorem quantumWeightCoordEquiv_basis {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (idx : WeightIdx n r) :
    quantumWeightCoordEquiv hq hμ r (weightSpaceBasis hq hμ r idx) = Pi.single idx 1 := by
  ext idx'; simp [quantumWeightCoordEquiv, Pi.single_apply, eq_comm]

theorem classicalWeightCoordEquiv_comp_equivClassical {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (Λ : Fin n → ℂ) (r : ℕ) (v : WeightSpace q μ r) :
    classicalWeightCoordEquiv Λ r (weightSpaceEquivClassical hq hμ Λ r v) =
      quantumWeightCoordEquiv hq hμ r v := by
  suffices h : (classicalWeightCoordEquiv Λ r).toLinearMap ∘ₗ
      (weightSpaceEquivClassical hq hμ Λ r).toLinearMap =
      (quantumWeightCoordEquiv hq hμ r).toLinearMap from LinearMap.congr_fun h v
  apply (weightSpaceBasis hq hμ r).ext; intro idx; simp

private noncomputable def endConjAlgEquiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (φ : V ≃ₗ[ℂ] W) : Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ W :=
  { φ.conj with
    map_mul' := fun A B ↦ by ext w; simp [LinearEquiv.conj_apply_apply]
    commutes' := fun c ↦ by
      ext w; simp [LinearEquiv.conj_apply_apply, Module.algebraMap_end_apply] }

/-- Transport of `Module.End ℂ (ClassicalWeightSpace Λ r)` to bounded operators on
`WeightIdx n r → ℂ`. -/
noncomputable def classicalEndToCLM {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) :
    Module.End ℂ (ClassicalWeightSpace Λ r) ≃ₐ[ℂ]
      ((WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ)) :=
  (endConjAlgEquiv (classicalWeightCoordEquiv Λ r)).trans
    (Module.End.toContinuousLinearMap (WeightIdx n r → ℂ))

/-- Transport of `Module.End ℂ (WeightSpace q μ r)` to bounded operators on
`WeightIdx n r → ℂ`. -/
noncomputable def quantumEndToCLM {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) :
    Module.End ℂ (WeightSpace q μ r) ≃ₐ[ℂ]
      ((WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ)) :=
  (endConjAlgEquiv (quantumWeightCoordEquiv hq hμ r)).trans
    (Module.End.toContinuousLinearMap (WeightIdx n r → ℂ))

theorem classicalEndToCLM_apply_single {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ)
    (T : Module.End ℂ (ClassicalWeightSpace Λ r)) (idx idx' : WeightIdx n r) :
    classicalEndToCLM Λ r T (Pi.single idx 1) idx' =
      (classicalWeightSpaceBasis Λ r).repr (T (classicalWeightSpaceBasis Λ r idx)) idx' := by
  change classicalWeightCoordEquiv Λ r
    (T ((classicalWeightCoordEquiv Λ r).symm (Pi.single idx 1))) idx' = _
  rw [← classicalWeightCoordEquiv_basis Λ r idx, LinearEquiv.symm_apply_apply]; rfl

theorem quantumEndToCLM_apply_single {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (T : Module.End ℂ (WeightSpace q μ r)) (idx idx' : WeightIdx n r) :
    quantumEndToCLM hq hμ r T (Pi.single idx 1) idx' =
      (weightSpaceBasis hq hμ r).repr (T (weightSpaceBasis hq hμ r idx)) idx' := by
  change quantumWeightCoordEquiv hq hμ r
    (T ((quantumWeightCoordEquiv hq hμ r).symm (Pi.single idx 1))) idx' = _
  rw [← quantumWeightCoordEquiv_basis hq hμ r idx, LinearEquiv.symm_apply_apply]; rfl

theorem quantumEndToCLM_eq_classicalEndToCLM_conj {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (Λ : Fin n → ℂ) (r : ℕ)
    (T : Module.End ℂ (WeightSpace q μ r)) :
    quantumEndToCLM hq hμ r T =
      classicalEndToCLM Λ r ((weightSpaceEquivClassical hq hμ Λ r).conj T) := by
  ext v idx
  change quantumWeightCoordEquiv hq hμ r (T ((quantumWeightCoordEquiv hq hμ r).symm v)) idx =
    classicalWeightCoordEquiv Λ r (weightSpaceEquivClassical hq hμ Λ r
      (T ((weightSpaceEquivClassical hq hμ Λ r).symm ((classicalWeightCoordEquiv Λ r).symm v)))) idx
  rw [classicalWeightCoordEquiv_comp_equivClassical]
  have harg : (quantumWeightCoordEquiv hq hμ r).symm v =
      (weightSpaceEquivClassical hq hμ Λ r).symm ((classicalWeightCoordEquiv Λ r).symm v) := by
    apply (quantumWeightCoordEquiv hq hμ r).injective
    rw [LinearEquiv.apply_symm_apply, ← classicalWeightCoordEquiv_comp_equivClassical,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [harg]

/-! ### Part 2: Classical Trigonometric `r`-Matrix and Semiclassical Limit of `R` (Appendix A.2,
  A.4) -/

/-- Raising endomorphism `e` on `ClassicalVerma Λ`. -/
noncomputable def sl2EndE (Λ : ℂ) : Module.End ℂ (ClassicalVerma Λ) :=
  LieModule.toEnd ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (ClassicalVerma Λ) sl2E

/-- Lowering endomorphism `f` on `ClassicalVerma Λ`. -/
noncomputable def sl2EndF (Λ : ℂ) : Module.End ℂ (ClassicalVerma Λ) :=
  LieModule.toEnd ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (ClassicalVerma Λ) sl2F

/-- Cartan endomorphism `h` on `ClassicalVerma Λ`. -/
noncomputable def sl2EndH (Λ : ℂ) : Module.End ℂ (ClassicalVerma Λ) :=
  LieModule.toEnd ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (ClassicalVerma Λ) sl2H

/-- Classical trigonometric `r`-matrix `\Omega_{Λ₁, Λ₂}(z)` on `M_{Λ₁} ⊗ M_{Λ₂}`
(Appendix A.2, L2172--2173). -/
noncomputable def classicalRMatrix (Λ₁ Λ₂ z : ℂ) : Module.End ℂ (ClassicalVermaPair Λ₁ Λ₂) :=
  (z - 1)⁻¹ • (z • TensorProduct.map (sl2EndE Λ₁) (sl2EndF Λ₂) +
    TensorProduct.map (sl2EndF Λ₁) (sl2EndE Λ₂) +
    ((z + 1) / 4) • (TensorProduct.map (sl2EndH Λ₁) (sl2EndH Λ₂) - (Λ₁ * Λ₂) • 1))

theorem classicalRMatrix_def (Λ₁ Λ₂ z : ℂ) :
    classicalRMatrix Λ₁ Λ₂ z =
      (z - 1)⁻¹ • (z • TensorProduct.map (sl2EndE Λ₁) (sl2EndF Λ₂) +
        TensorProduct.map (sl2EndF Λ₁) (sl2EndE Λ₂) +
        ((z + 1) / 4) • (TensorProduct.map (sl2EndH Λ₁) (sl2EndH Λ₂) - (Λ₁ * Λ₂) • 1)) := by
  rfl

/-- Explicit action of `classicalRMatrix Λ₁ Λ₂ z` on pure basis tensors `v_a ⊗ w_b`. -/
theorem classicalRMatrix_tmul (Λ₁ Λ₂ z : ℂ) (a b : ℕ) :
    classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) =
      ((z - 1)⁻¹ * z) • (match a with
        | 0 => 0
        | a' + 1 => ((a' + 1 : ℂ) * (Λ₁ - (a' : ℂ))) •
            (classicalVermaVec Λ₁ a' ⊗ₜ[ℂ] classicalVermaVec Λ₂ (b + 1))) +
      (z - 1)⁻¹ • (match b with
        | 0 => 0
        | b' + 1 => ((b' + 1 : ℂ) * (Λ₂ - (b' : ℂ))) •
            (classicalVermaVec Λ₁ (a + 1) ⊗ₜ[ℂ] classicalVermaVec Λ₂ b')) +
      ((z - 1)⁻¹ * ((z + 1) / 4) * ((Λ₁ - 2 * (a : ℂ)) * (Λ₂ - 2 * (b : ℂ)) - Λ₁ * Λ₂)) •
        (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) := by
  have h1 : ((TensorProduct.map (sl2EndH Λ₁) (sl2EndH Λ₂) -
      (Λ₁ * Λ₂) • (1 : Module.End ℂ (ClassicalVermaPair Λ₁ Λ₂))) :
        Module.End ℂ (ClassicalVermaPair Λ₁ Λ₂))
      (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) =
      ((Λ₁ - 2 * (a : ℂ)) * (Λ₂ - 2 * (b : ℂ)) - Λ₁ * Λ₂) •
        (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      TensorProduct.map_tmul, sl2EndH, LieModule.toEnd_apply_apply, sl2H_act_vec, smul_tmul',
      tmul_smul, smul_smul]
    rw [← TensorProduct.sub_tmul, ← sub_smul, mul_comm (Λ₂ - 2 * (b : ℂ))]
  have hE1 : TensorProduct.map (sl2EndE Λ₁) (sl2EndF Λ₂)
      (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) =
      match (generalizing := false) a with
      | 0 => 0
      | a' + 1 => ((a' + 1 : ℂ) * (Λ₁ - (a' : ℂ))) •
          (classicalVermaVec Λ₁ a' ⊗ₜ[ℂ] classicalVermaVec Λ₂ (b + 1)) := by
    rcases a with _ | a' <;>
      simp [sl2EndE, sl2EndF, smul_tmul']
  have hE2 : TensorProduct.map (sl2EndF Λ₁) (sl2EndE Λ₂)
      (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) =
      match (generalizing := false) b with
      | 0 => 0
      | b' + 1 => ((b' + 1 : ℂ) * (Λ₂ - (b' : ℂ))) •
          (classicalVermaVec Λ₁ (a + 1) ⊗ₜ[ℂ] classicalVermaVec Λ₂ b') := by
    rcases b with _ | b' <;>
      simp [sl2EndE, sl2EndF, tmul_smul]
  rw [classicalRMatrix_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, hE1, hE2, h1, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, mul_assoc]

@[simp]
theorem classicalRMatrix_vec_zero (Λ₁ Λ₂ z : ℂ) :
    classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ 0 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 0) = 0 := by
  rw [classicalRMatrix_tmul]; simp

/-- Explicit weight-one action of `\Omega_{Λ₁, Λ₂}(z)` on `f v_{Λ₁} ⊗ v_{Λ₂}`. -/
theorem classicalRMatrix_one_zero (Λ₁ Λ₂ z : ℂ) :
    classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ 1 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 0) =
      (-((z + 1) * Λ₂ / (2 * (z - 1)))) •
          (classicalVermaVec Λ₁ 1 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 0) +
        (z * Λ₁ / (z - 1)) • (classicalVermaVec Λ₁ 0 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 1) := by
  rw [classicalRMatrix_tmul]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, zero_add, one_mul, smul_zero,
    add_zero, smul_smul]
  rw [add_comm]; congr 1 <;> (congr 1; simp [div_eq_mul_inv]; ring)

/-- Explicit weight-one action of `\Omega_{Λ₁, Λ₂}(z)` on `v_{Λ₁} ⊗ f v_{Λ₂}`. -/
theorem classicalRMatrix_zero_one (Λ₁ Λ₂ z : ℂ) :
    classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ 0 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 1) =
      (Λ₂ / (z - 1)) • (classicalVermaVec Λ₁ 1 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 0) +
        (-((z + 1) * Λ₁ / (2 * (z - 1)))) •
          (classicalVermaVec Λ₁ 0 ⊗ₜ[ℂ] classicalVermaVec Λ₂ 1) := by
  rw [classicalRMatrix_tmul]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, zero_add, one_mul, smul_zero,
    zero_add, smul_smul]
  congr 1 <;> (congr 1; simp [div_eq_mul_inv]; ring)

/-- Matrix entry of `classicalRMatrix Λ₁ Λ₂ z` from `(a, b)` to `(c, d)`. -/
noncomputable def classicalRMatrixEntry (Λ₁ Λ₂ z : ℂ) (a b c d : ℕ) : ℂ :=
  (classicalVermaPairBasis Λ₁ Λ₂).repr
    (classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b)) (c, d)

private theorem repr_classical_tmul (Λ₁ Λ₂ : ℂ) (i j c d : ℕ) :
    (classicalVermaPairBasis Λ₁ Λ₂).repr
        (classicalVermaVec Λ₁ i ⊗ₜ[ℂ] classicalVermaVec Λ₂ j) (c, d) =
      if i = c ∧ j = d then 1 else 0 := by
  rw [← classicalVermaPairBasis_apply Λ₁ Λ₂ i j, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Prod.mk.injEq]

/-- Explicit closed form of `classicalRMatrixEntry`. -/
theorem classicalRMatrixEntry_eq (Λ₁ Λ₂ z : ℂ) (a b c d : ℕ) :
    classicalRMatrixEntry Λ₁ Λ₂ z a b c d =
      (if a = c + 1 ∧ b + 1 = d then
        (z - 1)⁻¹ * z * ((c + 1 : ℂ) * (Λ₁ - (c : ℂ))) else 0) +
      (if a + 1 = c ∧ b = d + 1 then (z - 1)⁻¹ * ((d + 1 : ℂ) * (Λ₂ - (d : ℂ))) else 0) +
      (if a = c ∧ b = d then
        (z - 1)⁻¹ * ((z + 1) / 4) * ((Λ₁ - 2 * (a : ℂ)) * (Λ₂ - 2 * (b : ℂ)) - Λ₁ * Λ₂)
      else 0) := by
  rw [classicalRMatrixEntry, classicalRMatrix_tmul]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    · rcases a with _ | a'
      · simp
      · simp only [map_smul, Finsupp.smul_apply, repr_classical_tmul, smul_eq_mul]
        by_cases h : a' = c ∧ b + 1 = d
        · rcases h with ⟨rfl, rfl⟩; simp [mul_assoc]
        · simp [h]
    · rcases b with _ | b'
      · simp
      · simp only [map_smul, Finsupp.smul_apply, repr_classical_tmul, smul_eq_mul]
        by_cases h : a + 1 = c ∧ b' = d
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
  · rw [repr_classical_tmul]; split_ifs <;> simp

/-- `classicalRMatrixEntry` vanishes whenever total degree is not preserved (`c + d ≠ a + b`). -/
theorem classicalRMatrixEntry_eq_zero_of_ne (Λ₁ Λ₂ z : ℂ) {a b c d : ℕ} (h : c + d ≠ a + b) :
    classicalRMatrixEntry Λ₁ Λ₂ z a b c d = 0 := by
  rw [classicalRMatrixEntry_eq, ite_eq_right (fun ⟨h1, h2⟩ ↦ by omega),
    ite_eq_right (fun ⟨h1, h2⟩ ↦ by omega), ite_eq_right (fun ⟨h1, h2⟩ ↦ by omega)]
  ring

/-- Expansion of `classicalRMatrix` on a pure tensor in terms of `classicalRMatrixEntry`. -/
theorem classicalRMatrix_tmul_eq_sum (Λ₁ Λ₂ z : ℂ) (a b : ℕ) :
    classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b) =
      ∑ c ∈ Finset.range (a + b + 1),
        classicalRMatrixEntry Λ₁ Λ₂ z a b c (a + b - c) •
          (classicalVermaVec Λ₁ c ⊗ₜ[ℂ] classicalVermaVec Λ₂ (a + b - c)) := by
  let B := classicalVermaPairBasis Λ₁ Λ₂
  let v := classicalRMatrix Λ₁ Λ₂ z (classicalVermaVec Λ₁ a ⊗ₜ[ℂ] classicalVermaVec Λ₂ b)
  have hsub : (B.repr v).support ⊆
      (Finset.range (a + b + 1)).image (fun c ↦ (c, a + b - c)) := by
    intro ⟨c, d⟩ hmem
    have hne : classicalRMatrixEntry Λ₁ Λ₂ z a b c d ≠ 0 := Finsupp.mem_support_iff.mp hmem
    have hcd : c + d = a + b := by
      by_contra h; exact hne (classicalRMatrixEntry_eq_zero_of_ne Λ₁ Λ₂ z h)
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
  calc v = Finsupp.linearCombination ℂ B (B.repr v) := (B.linearCombination_repr v).symm
    _ = ∑ p ∈ (Finset.range (a + b + 1)).image (fun c ↦ (c, a + b - c)), B.repr v p • B p := by
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ zero_smul _ _)
    _ = ∑ c ∈ Finset.range (a + b + 1),
          classicalRMatrixEntry Λ₁ Λ₂ z a b c (a + b - c) •
            (classicalVermaVec Λ₁ c ⊗ₜ[ℂ] classicalVermaVec Λ₂ (a + b - c)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [classicalVermaPairBasis_apply]; rfl

private theorem inv_sub_one_inv {z : ℂ} (hz : z ≠ 0) :
    (z⁻¹ - 1)⁻¹ = -(z - 1)⁻¹ * z ∧ (z⁻¹ - 1)⁻¹ * z⁻¹ = -(z - 1)⁻¹ ∧
      (z⁻¹ - 1)⁻¹ * ((z⁻¹ + 1) / 4) = -((z - 1)⁻¹ * ((z + 1) / 4)) := by
  have hzinv : (z⁻¹ - 1)⁻¹ = -(z - 1)⁻¹ * z := by
    by_cases hz1 : z = 1
    · subst hz1; simp
    · field_simp [hz, sub_ne_zero.mpr hz1, sub_ne_zero.mpr (inv_ne_one.mpr hz1)]; ring
  refine ⟨hzinv, ?_, ?_⟩
  · rw [hzinv, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  · rw [hzinv, show -(z - 1)⁻¹ * z * ((z⁻¹ + 1) / 4) = -(z - 1)⁻¹ * ((z * z⁻¹ + z) / 4) by ring,
      mul_inv_cancel₀ hz]; ring

/-- Skew-symmetry of `classicalRMatrixEntry`:
`\Omega_{Λ₂, Λ₁}(z⁻¹)_{ba}^{dc} = -\Omega_{Λ₁, Λ₂}(z)_{ab}^{cd}` for `z ≠ 0`. -/
theorem classicalRMatrixEntry_skew (Λ₁ Λ₂ : ℂ) {z : ℂ} (hz : z ≠ 0) (a b c d : ℕ) :
    classicalRMatrixEntry Λ₂ Λ₁ z⁻¹ b a d c = -classicalRMatrixEntry Λ₁ Λ₂ z a b c d := by
  obtain ⟨hzinv, h1, h2⟩ := inv_sub_one_inv hz
  rw [classicalRMatrixEntry_eq, classicalRMatrixEntry_eq, h1, h2, hzinv]
  simp only [and_comm (a := b = d + 1), and_comm (a := b + 1 = d), and_comm (a := b = d)]
  split_ifs <;> ring

/-- Classical unitarity / skew-symmetry: `P ∘ \Omega_{Λ₂, Λ₁}(z⁻¹) ∘ P = -\Omega_{Λ₁, Λ₂}(z)`
for `z ≠ 0`. -/
theorem classicalRMatrix_comm_conj_inv (Λ₁ Λ₂ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (TensorProduct.comm ℂ (ClassicalVerma Λ₂) (ClassicalVerma Λ₁)).conj
        (classicalRMatrix Λ₂ Λ₁ z⁻¹) =
      -classicalRMatrix Λ₁ Λ₂ z := by
  apply TensorProduct.ext'; intro x y
  obtain ⟨hzinv, h1, h2⟩ := inv_sub_one_inv hz
  simp only [LinearEquiv.conj_apply_apply, TensorProduct.comm_symm_tmul, classicalRMatrix_def,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    TensorProduct.map_tmul, map_smul, map_add, map_sub, TensorProduct.comm_tmul,
    LinearMap.neg_apply, smul_add, smul_smul]
  rw [h1, h2, hzinv, mul_comm Λ₂ Λ₁]; module

/-- Tensor-slot embedding `\Omega^{(a, b)}(z)` on `ClassicalVermaTensor Λ`. -/
noncomputable def classicalRMatrixOnTensor {n : ℕ} (Λ : Fin n → ℂ) (a b : Fin n) (_hab : a ≠ b)
    (z : ℂ) : Module.End ℂ (ClassicalVermaTensor Λ) :=
  (classicalVermaTensorBasis Λ).constr ℂ fun rv ↦
    ∑ c ∈ Finset.range (rv a + rv b + 1),
      classicalRMatrixEntry (Λ a) (Λ b) z (rv a) (rv b) c (rv a + rv b - c) •
        classicalVermaTensorVec Λ (Function.update (Function.update rv a c) b (rv a + rv b - c))

@[simp]
theorem classicalRMatrixOnTensor_vec {n : ℕ} (Λ : Fin n → ℂ) (a b : Fin n) (hab : a ≠ b)
    (z : ℂ) (rv : Fin n → ℕ) :
    classicalRMatrixOnTensor Λ a b hab z (classicalVermaTensorVec Λ rv) =
      ∑ c ∈ Finset.range (rv a + rv b + 1),
        classicalRMatrixEntry (Λ a) (Λ b) z (rv a) (rv b) c (rv a + rv b - c) •
          classicalVermaTensorVec Λ
            (Function.update (Function.update rv a c) b (rv a + rv b - c)) := by
  rw [← classicalVermaTensorBasis_apply Λ rv, classicalRMatrixOnTensor, Module.Basis.constr_basis]

/-- Updating two distinct coordinates `(a, b)` to `(c, rv a + rv b - c)` preserves the total sum. -/
theorem sum_update_pair_nat {n : ℕ} (rv : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) {c : ℕ}
    (hc : c ≤ rv a + rv b) :
    ∑ j : Fin n, Function.update (Function.update rv a c) b (rv a + rv b - c) j =
      ∑ j : Fin n, rv j := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.add_sum_erase Finset.univ
    (Function.update (Function.update rv a c) b (rv a + rv b - c)) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a)
    (Function.update (Function.update rv a c) b (rv a + rv b - c)) hb
  have h3 := Finset.add_sum_erase Finset.univ rv (Finset.mem_univ a)
  have h4 := Finset.add_sum_erase (Finset.univ.erase a) rv hb
  have hrest : ∑ j ∈ (Finset.univ.erase a).erase b,
      Function.update (Function.update rv a c) b (rv a + rv b - c) j =
      ∑ j ∈ (Finset.univ.erase a).erase b, rv j := Finset.sum_congr rfl fun j hj ↦ by
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1,
      Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
  simp only [Function.update_self, Function.update_of_ne hab] at h1 h2; omega

theorem classicalRMatrixOnTensor_mapsTo_weightSpace {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ)
    (a b : Fin n) (hab : a ≠ b) (z : ℂ) :
    ∀ v ∈ ClassicalWeightSpace Λ r,
      classicalRMatrixOnTensor Λ a b hab z v ∈ ClassicalWeightSpace Λ r := by
  intro v hv; rw [ClassicalWeightSpace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
  rintro _ ⟨idx, rfl⟩; rw [classicalRMatrixOnTensor_vec]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ ?_
  exact classicalVermaTensorVec_mem_weightSpace
    ((sum_update_pair_nat idx.1 hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).trans idx.2)

/-- Restriction of `\Omega^{(a, b)}(z)` to `ClassicalWeightSpace Λ r`. -/
noncomputable def classicalRMatrixOnWeight {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) (a b : Fin n)
    (hab : a ≠ b) (z : ℂ) : Module.End ℂ (ClassicalWeightSpace Λ r) :=
  LinearMap.restrict (classicalRMatrixOnTensor Λ a b hab z)
    (classicalRMatrixOnTensor_mapsTo_weightSpace Λ r a b hab z)

theorem classicalRMatrixOnWeight_basis_apply {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) (a b : Fin n)
    (hab : a ≠ b) (z : ℂ) (idx : WeightIdx n r) :
    classicalRMatrixOnWeight Λ r a b hab z (classicalWeightSpaceBasis Λ r idx) =
      ∑ c ∈ (Finset.range (idx.1 a + idx.1 b + 1)).attach,
        classicalRMatrixEntry (Λ a) (Λ b) z (idx.1 a) (idx.1 b) c.1 (idx.1 a + idx.1 b - c.1) •
          classicalWeightSpaceBasis Λ r ⟨Function.update (Function.update idx.1 a c.1) b
            (idx.1 a + idx.1 b - c.1),
            (sum_update_pair_nat idx.1 hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp c.2))).trans
              idx.2⟩ := by
  apply Subtype.ext
  change classicalRMatrixOnTensor Λ a b hab z
    (classicalWeightSpaceBasis Λ r idx : ClassicalVermaTensor Λ) = _
  rw [classicalWeightSpaceBasis_apply, classicalRMatrixOnTensor_vec, Submodule.coe_sum,
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

/-- Skew-symmetry of `\Omega^{(a, b)}(z)` on `ClassicalVermaTensor Λ` for `z ≠ 0`:
`\Omega^{(b, a)}(z⁻¹) = -\Omega^{(a, b)}(z)`. -/
theorem classicalRMatrixOnTensor_skew {n : ℕ} (Λ : Fin n → ℂ) {a b : Fin n} (hab : a ≠ b)
    {z : ℂ} (hz : z ≠ 0) :
    classicalRMatrixOnTensor Λ b a hab.symm z⁻¹ = -classicalRMatrixOnTensor Λ a b hab z := by
  apply (classicalVermaTensorBasis Λ).ext; intro rv
  simp only [classicalVermaTensorBasis_apply, classicalRMatrixOnTensor_vec, LinearMap.neg_apply,
    ← Finset.sum_neg_distrib]
  rw [add_comm (rv b) (rv a), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcle : c ≤ rv a + rv b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hidx : rv a + rv b + 1 - 1 - c = rv a + rv b - c := by omega
  have hsub : rv a + rv b - (rv a + rv b - c) = c := by omega
  rw [hidx, hsub, classicalRMatrixEntry_skew (Λ a) (Λ b) hz, neg_smul,
    Function.update_comm hab.symm]

/-- Skew-symmetry of `\Omega^{(a, b)}(z)` on `ClassicalWeightSpace Λ r` for `z ≠ 0`. -/
theorem classicalRMatrixOnWeight_skew {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ) {a b : Fin n}
    (hab : a ≠ b) {z : ℂ} (hz : z ≠ 0) :
    classicalRMatrixOnWeight Λ r b a hab.symm z⁻¹ = -classicalRMatrixOnWeight Λ r a b hab z := by
  ext v; exact LinearMap.congr_fun (classicalRMatrixOnTensor_skew Λ hab hz) v.1

/-- Classical `r`-matrices acting on disjoint tensor factors commute. -/
theorem classicalRMatrixOnTensor_comm_of_disjoint {n : ℕ} (Λ : Fin n → ℂ) {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (z w : ℂ) :
    classicalRMatrixOnTensor Λ a b hab z ∘ₗ classicalRMatrixOnTensor Λ c d hcd w =
      classicalRMatrixOnTensor Λ c d hcd w ∘ₗ classicalRMatrixOnTensor Λ a b hab z := by
  apply (classicalVermaTensorBasis Λ).ext; intro rv
  simp only [LinearMap.comp_apply, classicalVermaTensorBasis_apply,
    classicalRMatrixOnTensor_vec, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Function.update_of_ne had, Function.update_of_ne hac, Function.update_of_ne hbd,
    Function.update_of_ne hbc, Function.update_of_ne had.symm, Function.update_of_ne hac.symm,
    Function.update_of_ne hbd.symm, Function.update_of_ne hbc.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]; congr 2
  rw [Function.update_comm had.symm, Function.update_comm hac.symm,
    Function.update_comm hbd.symm, Function.update_comm hbc.symm]

/-- Disjoint classical `r`-matrices commute on every weight subspace `ClassicalWeightSpace Λ r`. -/
theorem classicalRMatrixOnWeight_comm_of_disjoint {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (z w : ℂ) :
    classicalRMatrixOnWeight Λ r a b hab z ∘ₗ classicalRMatrixOnWeight Λ r c d hcd w =
      classicalRMatrixOnWeight Λ r c d hcd w ∘ₗ classicalRMatrixOnWeight Λ r a b hab z := by
  ext v; exact LinearMap.congr_fun
    (classicalRMatrixOnTensor_comm_of_disjoint Λ hab hcd hac had hbc hbd z w) v.1

private def finTwoNatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
  ⟨fun rv ↦ (rv 0, rv 1), fun p ↦ ![p.1, p.2], fun rv ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩

/-- Canonical linear equivalence `ClassicalVermaTensor ![Λ₁, Λ₂] ≃ₗ[ℂ] M_{Λ₁} ⊗ M_{Λ₂}`. -/
noncomputable def classicalVermaTensorTwoEquiv (Λ₁ Λ₂ : ℂ) :
    ClassicalVermaTensor ![Λ₁, Λ₂] ≃ₗ[ℂ] ClassicalVermaPair Λ₁ Λ₂ :=
  (classicalVermaTensorBasis ![Λ₁, Λ₂]).equiv (classicalVermaPairBasis Λ₁ Λ₂) finTwoNatEquiv

@[simp]
theorem classicalVermaTensorTwoEquiv_vec (Λ₁ Λ₂ : ℂ) (rv : Fin 2 → ℕ) :
    classicalVermaTensorTwoEquiv Λ₁ Λ₂ (classicalVermaTensorVec ![Λ₁, Λ₂] rv) =
      classicalVermaVec Λ₁ (rv 0) ⊗ₜ[ℂ] classicalVermaVec Λ₂ (rv 1) := by
  rw [← classicalVermaTensorBasis_apply ![Λ₁, Λ₂] rv, classicalVermaTensorTwoEquiv,
    Module.Basis.equiv_apply]
  exact classicalVermaPairBasis_apply Λ₁ Λ₂ (rv 0) (rv 1)

/-- Compatibility of `classicalRMatrixOnTensor` for `(0, 1)` with binary `classicalRMatrix`. -/
theorem classicalVermaTensorTwoEquiv_rMatrixOnTensor_zero_one (Λ₁ Λ₂ z : ℂ)
    (v : ClassicalVermaTensor ![Λ₁, Λ₂]) :
    classicalVermaTensorTwoEquiv Λ₁ Λ₂
        (classicalRMatrixOnTensor ![Λ₁, Λ₂] 0 1 (by decide) z v) =
      classicalRMatrix Λ₁ Λ₂ z (classicalVermaTensorTwoEquiv Λ₁ Λ₂ v) := by
  suffices h : (classicalVermaTensorTwoEquiv Λ₁ Λ₂).toLinearMap ∘ₗ
      classicalRMatrixOnTensor ![Λ₁, Λ₂] 0 1 (by decide) z =
      classicalRMatrix Λ₁ Λ₂ z ∘ₗ (classicalVermaTensorTwoEquiv Λ₁ Λ₂).toLinearMap from
    LinearMap.congr_fun h v
  apply (classicalVermaTensorBasis ![Λ₁, Λ₂]).ext; intro rv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, classicalVermaTensorBasis_apply,
    classicalRMatrixOnTensor_vec, classicalVermaTensorTwoEquiv_vec,
    classicalRMatrix_tmul_eq_sum, map_sum, map_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Compatibility of `classicalRMatrixOnTensor` for `(1, 0)` with swapped `classicalRMatrix`. -/
theorem classicalVermaTensorTwoEquiv_rMatrixOnTensor_one_zero (Λ₁ Λ₂ z : ℂ)
    (v : ClassicalVermaTensor ![Λ₁, Λ₂]) :
    classicalVermaTensorTwoEquiv Λ₁ Λ₂
        (classicalRMatrixOnTensor ![Λ₁, Λ₂] 1 0 (by decide) z v) =
      (TensorProduct.comm ℂ (ClassicalVerma Λ₂) (ClassicalVerma Λ₁)).conj
        (classicalRMatrix Λ₂ Λ₁ z) (classicalVermaTensorTwoEquiv Λ₁ Λ₂ v) := by
  suffices h : (classicalVermaTensorTwoEquiv Λ₁ Λ₂).toLinearMap ∘ₗ
      classicalRMatrixOnTensor ![Λ₁, Λ₂] 1 0 (by decide) z =
      ((TensorProduct.comm ℂ (ClassicalVerma Λ₂) (ClassicalVerma Λ₁)).conj
        (classicalRMatrix Λ₂ Λ₁ z)) ∘ₗ (classicalVermaTensorTwoEquiv Λ₁ Λ₂).toLinearMap from
    LinearMap.congr_fun h v
  apply (classicalVermaTensorBasis ![Λ₁, Λ₂]).ext; intro rv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, classicalVermaTensorBasis_apply,
    classicalRMatrixOnTensor_vec, classicalVermaTensorTwoEquiv_vec,
    LinearEquiv.conj_apply_apply, TensorProduct.comm_symm_tmul, classicalRMatrix_tmul_eq_sum,
    map_sum, map_smul, TensorProduct.comm_tmul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-! #### Semiclassical Expansion `R_{Λ₁, Λ₂}(z; 1 - ε) = 1 + 2 ε Ω_{Λ₁, Λ₂}(z) + O(ε^2)`
(Appendix A.4, L2287) -/

private theorem hasDerivAt_one_sub_cpow (Λ : ℂ) :
    HasDerivAt (fun ε : ℂ ↦ (1 - ε) ^ Λ) (-Λ) 0 := by
  have h1 : HasDerivAt (fun ε : ℂ ↦ 1 - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  simpa using h1.cpow_const (c := Λ) (by simp [Complex.mem_slitPlane_iff])

private theorem hasDerivAt_one_sub_inv_sq_pow_mul_cpow (a : ℕ) (Λ : ℂ) :
    HasDerivAt (fun ε : ℂ ↦ ((1 - ε)⁻¹ ^ 2) ^ a * (1 - ε) ^ Λ) (2 * (a : ℂ) - Λ) 0 := by
  have h1 : HasDerivAt (fun ε : ℂ ↦ 1 - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have hinv : HasDerivAt (fun ε : ℂ ↦ (1 - ε)⁻¹) 1 0 := by
    simpa using h1.fun_inv (by norm_num : (1 - (0 : ℂ)) ≠ 0)
  have hsq : HasDerivAt (fun ε : ℂ ↦ (1 - ε)⁻¹ ^ 2) 2 0 := by
    simpa using hinv.fun_pow 2
  have hpow : HasDerivAt (fun ε : ℂ ↦ ((1 - ε)⁻¹ ^ 2) ^ a) (2 * (a : ℂ)) 0 := by
    simpa [mul_comm] using hsq.fun_pow a
  convert hpow.fun_mul (hasDerivAt_one_sub_cpow Λ) using 1; simp; ring

private theorem differentiableAt_mvPoly_eval {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    {g : Fin m → ℂ → ℂ} (hg : ∀ i, DifferentiableAt ℂ (g i) 0) :
    DifferentiableAt ℂ (fun ε ↦ MvPolynomial.eval (fun i ↦ g i ε) P) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hg i)

private theorem differentiableAt_rMatrixDenom (Λ₁ Λ₂ z : ℂ) (r : ℕ) :
    DifferentiableAt ℂ
      (fun ε : ℂ ↦ rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z r) 0 := by
  induction r with
  | zero => simp [rMatrixDenom_zero]
  | succ r ih =>
    have heq : (fun ε : ℂ ↦ rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z (r + 1)) =
        fun ε ↦ rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z r *
          ((1 - ε) ^ Λ₁ * (1 - ε) ^ Λ₂ - ((1 - ε) ^ 2) ^ r * z) :=
      funext fun ε ↦ rMatrixDenom_succ _ _ _ _ _
    rw [heq]
    exact ih.mul (((hasDerivAt_one_sub_cpow Λ₁).differentiableAt.mul
      (hasDerivAt_one_sub_cpow Λ₂).differentiableAt).sub
      ((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2).pow r |>.mul
        (differentiableAt_const z)))

private theorem differentiableAt_rMatrixEntry (Λ₁ Λ₂ : ℂ) {z : ℂ} (hz : z ≠ 1) (a b c d : ℕ) :
    DifferentiableAt ℂ
      (fun ε : ℂ ↦ rMatrixEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z a b c d) 0 := by
  let P : MvPolynomial (Fin 5) ℂ :=
    rMatrixNumCoeff (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (MvPolynomial.X 3) (MvPolynomial.X 4) a b c d
  let g : Fin 5 → ℂ → ℂ := ![fun ε ↦ (1 - ε) ^ 2, fun ε ↦ (1 - ε)⁻¹ ^ 2,
    fun ε ↦ (1 - ε) ^ Λ₁, fun ε ↦ (1 - ε) ^ Λ₂, fun _ ↦ z]
  have hnum : DifferentiableAt ℂ
      (fun ε : ℂ ↦ rMatrixNumEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z a b c d) 0 := by
    have heq : (fun ε : ℂ ↦ rMatrixNumEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z a b c d) =
        fun ε ↦ MvPolynomial.eval (fun i ↦ g i ε) P := funext fun ε ↦ by
      rw [rMatrixNumEntry_def]
      simpa [P, g, MvPolynomial.eval_X] using (map_rMatrixNumCoeff
        (MvPolynomial.eval (fun i ↦ g i ε)) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) a b c d).symm
    rw [heq]; refine differentiableAt_mvPoly_eval P fun i ↦ ?_
    fin_cases i
    · exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2
    · exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv (by norm_num)).pow 2
    · exact (hasDerivAt_one_sub_cpow Λ₁).differentiableAt
    · exact (hasDerivAt_one_sub_cpow Λ₂).differentiableAt
    · exact differentiableAt_const z
  have heq : (fun ε : ℂ ↦ rMatrixEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z a b c d) =
      fun ε ↦ rMatrixNumEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z a b c d /
        rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z (a + b) :=
    funext fun ε ↦ rMatrixEntry_def _ _ _ _ _ _ _ _
  rw [heq]
  refine hnum.div (differentiableAt_rMatrixDenom Λ₁ Λ₂ z (a + b)) ?_
  rw [sub_zero, Complex.one_cpow, Complex.one_cpow, rMatrixDenom_def]
  simpa using pow_ne_zero (a + b) (sub_ne_zero.mpr hz.symm)

/-- At `q = 1, μ₁ = μ₂ = 1`, the trigonometric `R`-matrix reduces to the identity for `z ≠ 1`. -/
theorem rMatrixEntry_one_one_one {z : ℂ} (hz : z ≠ 1) (a b c d : ℕ) :
    rMatrixEntry 1 1 1 z a b c d = if a = c ∧ b = d then 1 else 0 := by
  have hd : rMatrixDenom 1 1 1 z (a + b) ≠ 0 := by
    rw [rMatrixDenom_def]; simpa using pow_ne_zero (a + b) (sub_ne_zero.mpr hz.symm)
  have huniq := rMatrix_unique (x := z) one_ne_zero one_ne_zero one_ne_zero (a + b) hd
    LinearMap.id rfl (fun i j _ ↦ by simp [opX1_tmul, opY1_tmul])
    (fun i j _ ↦ by simp [opX2_tmul, opY2_tmul]) a b le_rfl
  rw [← vermaPairBasis_repr_rMatrix one_ne_zero one_ne_zero one_ne_zero z a b c d, ← huniq,
    LinearMap.id_apply, ← vermaPairBasis_apply one_ne_zero one_ne_zero one_ne_zero a b,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Prod.mk.injEq]

private theorem rMatrixEntry_intertwine {q μ₁ μ₂ z : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0)
    (hμ₂ : μ₂ ≠ 0) (a b c d : ℕ) (hd : rMatrixDenom q μ₁ μ₂ z (a + b + 1) ≠ 0) :
    (rMatrixEntry q μ₁ μ₂ z (a + 1) b c d +
        ((q⁻¹ ^ 2) ^ a * μ₁) * rMatrixEntry q μ₁ μ₂ z a (b + 1) c d =
      (match c with
        | 0 => (0 : ℂ)
        | c' + 1 => ((q⁻¹ ^ 2) ^ d * μ₂) * rMatrixEntry q μ₁ μ₂ z a b c' d) +
      (match d with
        | 0 => (0 : ℂ)
        | d' + 1 => rMatrixEntry q μ₁ μ₂ z a b c d')) ∧
    (((q⁻¹ ^ 2) ^ b * μ₂) * rMatrixEntry q μ₁ μ₂ z (a + 1) b c d +
        z * rMatrixEntry q μ₁ μ₂ z a (b + 1) c d =
      (match c with
        | 0 => (0 : ℂ)
        | c' + 1 => rMatrixEntry q μ₁ μ₂ z a b c' d) +
      (match d with
        | 0 => (0 : ℂ)
        | d' + 1 => (z * ((q⁻¹ ^ 2) ^ c * μ₁)) * rMatrixEntry q μ₁ μ₂ z a b c d')) := by
  have hpt : ∀ u w x y, (vermaPairBasis hq hμ₁ hμ₂).repr
      (TauCeti.UqSl2.VermaModule.vec q μ₁ u ⊗ₜ[ℂ] TauCeti.UqSl2.VermaModule.vec q μ₂ w) (x, y) =
      if u = x ∧ w = y then 1 else 0 := fun u w x y ↦ by
    rw [← vermaPairBasis_apply hq hμ₁ hμ₂ u w, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Prod.mk.injEq]
  have hY1 : ∀ v, (vermaPairBasis hq hμ₁ hμ₂).repr (opY1 q μ₁ μ₂ v) (c, d) =
      (match c with
        | 0 => (0 : ℂ)
        | c' + 1 => ((q⁻¹ ^ 2) ^ d * μ₂) * (vermaPairBasis hq hμ₁ hμ₂).repr v (c', d)) +
      (match d with
        | 0 => (0 : ℂ)
        | d' + 1 => (vermaPairBasis hq hμ₁ hμ₂).repr v (c, d')) := by
    intro v
    let L : VermaPair q μ₁ μ₂ →ₗ[ℂ] ℂ :=
      (match c with
        | 0 => 0
        | c' + 1 => ((q⁻¹ ^ 2) ^ d * μ₂) • (vermaPairBasis hq hμ₁ hμ₂).coord (c', d)) +
      (match d with
        | 0 => 0
        | d' + 1 => (vermaPairBasis hq hμ₁ hμ₂).coord (c, d'))
    suffices hL : (vermaPairBasis hq hμ₁ hμ₂).coord (c, d) ∘ₗ opY1 q μ₁ μ₂ = L by
      have hv := LinearMap.congr_fun hL v
      rcases c with _ | c' <;> rcases d with _ | d' <;> simpa [L] using hv
    apply (vermaPairBasis hq hμ₁ hμ₂).ext; rintro ⟨i, j⟩
    simp only [L, LinearMap.comp_apply, LinearMap.add_apply, vermaPairBasis_apply, opY1_tmul,
      map_add, map_smul, Module.Basis.coord_apply]
    rcases c with _ | c' <;> rcases d with _ | d' <;>
      simp only [LinearMap.zero_apply, LinearMap.smul_apply, Module.Basis.coord_apply, hpt,
        Nat.succ.injEq, smul_eq_mul] <;> split_ifs <;> simp_all
  have hY2 : ∀ v, (vermaPairBasis hq hμ₁ hμ₂).repr (opY2 q μ₁ μ₂ z v) (c, d) =
      (match c with
        | 0 => (0 : ℂ)
        | c' + 1 => (vermaPairBasis hq hμ₁ hμ₂).repr v (c', d)) +
      (match d with
        | 0 => (0 : ℂ)
        | d' + 1 => (z * ((q⁻¹ ^ 2) ^ c * μ₁)) * (vermaPairBasis hq hμ₁ hμ₂).repr v (c, d')) := by
    intro v
    let L : VermaPair q μ₁ μ₂ →ₗ[ℂ] ℂ :=
      (match c with
        | 0 => 0
        | c' + 1 => (vermaPairBasis hq hμ₁ hμ₂).coord (c', d)) +
      (match d with
        | 0 => 0
        | d' + 1 => (z * ((q⁻¹ ^ 2) ^ c * μ₁)) • (vermaPairBasis hq hμ₁ hμ₂).coord (c, d'))
    suffices hL : (vermaPairBasis hq hμ₁ hμ₂).coord (c, d) ∘ₗ opY2 q μ₁ μ₂ z = L by
      have hv := LinearMap.congr_fun hL v
      rcases c with _ | c' <;> rcases d with _ | d' <;> simpa [L] using hv
    apply (vermaPairBasis hq hμ₁ hμ₂).ext; rintro ⟨i, j⟩
    simp only [L, LinearMap.comp_apply, LinearMap.add_apply, vermaPairBasis_apply, opY2_tmul,
      map_add, map_smul, Module.Basis.coord_apply]
    rcases c with _ | c' <;> rcases d with _ | d' <;>
      simp only [LinearMap.zero_apply, LinearMap.smul_apply, Module.Basis.coord_apply, hpt,
        Nat.succ.injEq, smul_eq_mul] <;> split_ifs <;> simp_all
  constructor
  · have h1 := congrArg (fun v ↦ (vermaPairBasis hq hμ₁ hμ₂).repr v (c, d))
      (rMatrix_opX1 hq hμ₁ hμ₂ z a b hd)
    rw [opX1_tmul, map_add, map_smul, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, hY1, vermaPairBasis_repr_rMatrix, vermaPairBasis_repr_rMatrix] at h1
    rcases c with _ | c' <;> rcases d with _ | d' <;>
      simpa only [vermaPairBasis_repr_rMatrix] using h1
  · have h2 := congrArg (fun v ↦ (vermaPairBasis hq hμ₁ hμ₂).repr v (c, d))
      (rMatrix_opX2 hq hμ₁ hμ₂ z a b hd)
    rw [opX2_tmul, map_add, map_smul, map_smul, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hY2,
      vermaPairBasis_repr_rMatrix, vermaPairBasis_repr_rMatrix] at h2
    rcases c with _ | c' <;> rcases d with _ | d' <;>
      simpa only [vermaPairBasis_repr_rMatrix] using h2

private theorem classicalRMatrixEntry_intertwine (Λ₁ Λ₂ : ℂ) {z : ℂ} (hz : z ≠ 1) (i j u w : ℕ) :
    (2 * classicalRMatrixEntry Λ₁ Λ₂ z (i + 1) j u w +
        2 * classicalRMatrixEntry Λ₁ Λ₂ z i (j + 1) u w -
      ((match u with | 0 => 0 | u' + 1 => 2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u' w) +
        (match w with | 0 => 0 | w' + 1 => 2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u w')) =
      (Λ₁ - 2 * (i : ℂ)) * (if i = u ∧ j + 1 = w then 1 else 0) -
        (Λ₂ - 2 * (j : ℂ)) * (if i + 1 = u ∧ j = w then 1 else 0)) ∧
    (2 * classicalRMatrixEntry Λ₁ Λ₂ z (i + 1) j u w +
        z * (2 * classicalRMatrixEntry Λ₁ Λ₂ z i (j + 1) u w) -
      ((match u with | 0 => 0 | u' + 1 => 2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u' w) +
        (match w with | 0 => 0 | w' + 1 => z * (2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u w'))) =
      (Λ₂ - 2 * (j : ℂ)) * (if i + 1 = u ∧ j = w then 1 else 0) -
        z * (Λ₁ - 2 * (i : ℂ)) * (if i = u ∧ j + 1 = w then 1 else 0)) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hzero : ∀ a b c d, ¬(a = c + 1 ∧ b + 1 = d) → ¬(a + 1 = c ∧ b = d + 1) →
      ¬(a = c ∧ b = d) → classicalRMatrixEntry Λ₁ Λ₂ z a b c d = 0 := fun a b c d h1 h2 h3 ↦ by
    rw [classicalRMatrixEntry_eq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring
  have h10 : ∀ a b, classicalRMatrixEntry Λ₁ Λ₂ z (a + 1) b a (b + 1) =
      (z - 1)⁻¹ * z * ((a + 1 : ℂ) * (Λ₁ - (a : ℂ))) := fun a b ↦ by
    rw [classicalRMatrixEntry_eq, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have h01 : ∀ a b, classicalRMatrixEntry Λ₁ Λ₂ z a (b + 1) (a + 1) b =
      (z - 1)⁻¹ * ((b + 1 : ℂ) * (Λ₂ - (b : ℂ))) := fun a b ↦ by
    rw [classicalRMatrixEntry_eq, ite_eq_right (by omega),
      ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)]; ring
  have h00 : ∀ a b, classicalRMatrixEntry Λ₁ Λ₂ z a b a b =
      (z - 1)⁻¹ * ((z + 1) / 4) * ((Λ₁ - 2 * (a : ℂ)) * (Λ₂ - 2 * (b : ℂ)) - Λ₁ * Λ₂) :=
    fun a b ↦ by
      rw [classicalRMatrixEntry_eq, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]; ring
  by_cases h1 : u = i ∧ w = j + 1
  · rcases h1 with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun ⟨_, _⟩ ↦ by omega)]
    rcases u with _ | u'
    · dsimp only; rw [h10 0 j, h00 0 (j + 1), h00 0 j]
      constructor <;> (push_cast; field_simp [hz1]; ring)
    · dsimp only; rw [h10 (u' + 1) j, h00 (u' + 1) (j + 1), h10 u' j, h00 (u' + 1) j]
      constructor <;> (push_cast; field_simp [hz1]; ring)
  · by_cases h2 : u = i + 1 ∧ w = j
    · rcases h2 with ⟨rfl, rfl⟩
      rw [ite_eq_right (fun ⟨_, _⟩ ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
      rcases w with _ | w'
      · dsimp only; rw [h00 (i + 1) 0, h01 i 0, h00 i 0]
        constructor <;> (push_cast; field_simp [hz1]; ring)
      · dsimp only; rw [h00 (i + 1) (w' + 1), h01 i (w' + 1), h00 i (w' + 1), h01 i w']
        constructor <;> (push_cast; field_simp [hz1]; ring)
    · by_cases h3 : u = i + 2 ∧ w + 1 = j
      · rcases h3 with ⟨rfl, rfl⟩
        rcases w with _ | w'
        · dsimp only
          rw [h01 (i + 1) 0, h01 i 0, hzero i 2 (i + 2) 0 (by omega) (by omega) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
          constructor <;> ring
        · dsimp only
          rw [h01 (i + 1) (w' + 1), h01 i (w' + 1),
            hzero i (w' + 2 + 1) (i + 2) (w' + 1) (by omega) (by omega) (by omega),
            hzero i (w' + 2) (i + 2) w' (by omega) (by omega) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
          constructor <;> ring
      · by_cases h4 : u + 1 = i ∧ w = j + 2
        · rcases h4 with ⟨rfl, rfl⟩
          rcases u with _ | u'
          · dsimp only
            rw [h10 0 (j + 1), h10 0 j, hzero 2 j 0 (j + 2) (by omega) (by omega) (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            constructor <;> ring
          · dsimp only
            rw [h10 (u' + 1) (j + 1), h10 (u' + 1) j,
              hzero (u' + 2 + 1) j (u' + 1) (j + 2) (by omega) (by omega) (by omega),
              hzero (u' + 2) j u' (j + 2) (by omega) (by omega) (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            constructor <;> ring
        · have e1 : classicalRMatrixEntry Λ₁ Λ₂ z (i + 1) j u w = 0 := hzero _ _ _ _
            (fun ⟨_, _⟩ ↦ h1 ⟨by omega, by omega⟩) (fun ⟨_, _⟩ ↦ h3 ⟨by omega, by omega⟩)
            (fun ⟨_, _⟩ ↦ h2 ⟨by omega, by omega⟩)
          have e2 : classicalRMatrixEntry Λ₁ Λ₂ z i (j + 1) u w = 0 := hzero _ _ _ _
            (fun ⟨_, _⟩ ↦ h4 ⟨by omega, by omega⟩) (fun ⟨_, _⟩ ↦ h2 ⟨by omega, by omega⟩)
            (fun ⟨_, _⟩ ↦ h1 ⟨by omega, by omega⟩)
          have eu : (match u with
              | 0 => (0 : ℂ) | u' + 1 => 2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u' w) = 0 := by
            rcases u with _ | u'
            · rfl
            · dsimp only; rw [hzero _ _ _ _ (fun ⟨_, _⟩ ↦ h1 ⟨by omega, by omega⟩)
                (fun ⟨_, _⟩ ↦ h3 ⟨by omega, by omega⟩) (fun ⟨_, _⟩ ↦ h2 ⟨by omega, by omega⟩),
                mul_zero]
          have ew0 : ∀ c : ℂ, (match w with
              | 0 => (0 : ℂ) | w' + 1 => c * classicalRMatrixEntry Λ₁ Λ₂ z i j u w') = 0 :=
            fun c ↦ by
            rcases w with _ | w'
            · rfl
            · dsimp only; rw [hzero _ _ _ _ (fun ⟨_, _⟩ ↦ h4 ⟨by omega, by omega⟩)
                (fun ⟨_, _⟩ ↦ h2 ⟨by omega, by omega⟩) (fun ⟨_, _⟩ ↦ h1 ⟨by omega, by omega⟩),
                mul_zero]
          have ew1 := ew0 2
          have ew2 : (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => z * (2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u w')) = 0 := by
            simpa [mul_assoc] using ew0 (z * 2)
          rw [e1, e2, eu, ew1, ew2, ite_eq_right (fun ⟨_, _⟩ ↦ h1 ⟨by omega, by omega⟩),
            ite_eq_right (fun ⟨_, _⟩ ↦ h2 ⟨by omega, by omega⟩)]
          constructor <;> ring

/-- Semiclassical expansion of the trigonometric `R`-matrix:
`R_{Λ₁, Λ₂}(z; 1 - ε) = 1 + 2 ε Ω_{Λ₁, Λ₂}(z) + O(ε^2)` entrywise for all `a, b, c, d` and
`z ≠ 1` (Appendix A.4, L2287). -/
theorem hasDerivAt_rMatrixEntry_one_sub (Λ₁ Λ₂ : ℂ) {z : ℂ} (hz : z ≠ 1) (a b c d : ℕ) :
    HasDerivAt
      (fun ε : ℂ ↦ rMatrixEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z a b c d)
      (2 * classicalRMatrixEntry Λ₁ Λ₂ z a b c d) 0 := by
  let Rfn (i j u w : ℕ) (ε : ℂ) : ℂ :=
    rMatrixEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z i j u w
  let R' (i j u w : ℕ) : ℂ := deriv (Rfn i j u w) 0
  have hdiff : ∀ i j u w, HasDerivAt (Rfn i j u w) (R' i j u w) 0 := fun i j u w ↦
    (differentiableAt_rMatrixEntry Λ₁ Λ₂ hz i j u w).hasDerivAt
  have hval0 : ∀ i j u w, Rfn i j u w 0 = if i = u ∧ j = w then 1 else 0 := fun i j u w ↦ by
    simp only [Rfn, sub_zero, Complex.one_cpow]; exact rMatrixEntry_one_one_one hz i j u w
  have hev_nz : ∀ r : ℕ, ∀ᶠ ε : ℂ in 𝓝 0, (1 - ε ≠ 0) ∧
      ((1 - ε) ^ Λ₁ ≠ 0) ∧ ((1 - ε) ^ Λ₂ ≠ 0) ∧
      rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z r ≠ 0 := fun r ↦ by
    have h1 : ∀ᶠ ε : ℂ in 𝓝 0, 1 - ε ≠ 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_sub 1).continuousAt.eventually_ne
        (by norm_num : (1 - (0 : ℂ)) ≠ 0)
    have hden : ∀ᶠ ε : ℂ in 𝓝 0,
        rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) z r ≠ 0 := by
      refine (differentiableAt_rMatrixDenom Λ₁ Λ₂ z r).continuousAt.eventually_ne ?_
      rw [sub_zero, Complex.one_cpow, Complex.one_cpow, rMatrixDenom_def]
      simpa using pow_ne_zero r (sub_ne_zero.mpr hz.symm)
    filter_upwards [h1, hden] with ε h1ε hdε
    refine ⟨h1ε, ?_, ?_, hdε⟩ <;>
      (rw [Complex.cpow_def_of_ne_zero h1ε]; exact Complex.exp_ne_zero _)
  have hR'0 : ∀ u w, R' 0 0 u w = 0 := fun u w ↦ by
    have hev : Rfn 0 0 u w =ᶠ[𝓝 0] fun _ ↦ if 0 = u ∧ 0 = w then 1 else 0 := by
      filter_upwards [hev_nz 0] with ε ⟨hq, hμ₁, hμ₂, _⟩
      dsimp only [Rfn]
      rw [← vermaPairBasis_repr_rMatrix hq hμ₁ hμ₂ z 0 0 u w, rMatrix_vec_zero,
        ← vermaPairBasis_apply hq hμ₁ hμ₂ 0 0, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Prod.mk.injEq]
    exact ((hasDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq hev).deriv
  have hrel : ∀ i j u w,
      (R' (i + 1) j u w + R' i (j + 1) u w -
        ((match u with | 0 => (0 : ℂ) | u' + 1 => R' i j u' w) +
          (match w with | 0 => (0 : ℂ) | w' + 1 => R' i j u w')) =
        (Λ₁ - 2 * (i : ℂ)) * (if i = u ∧ j + 1 = w then 1 else 0) -
          (Λ₂ - 2 * (j : ℂ)) * (if i + 1 = u ∧ j = w then 1 else 0)) ∧
      (R' (i + 1) j u w + z * R' i (j + 1) u w -
        ((match u with | 0 => (0 : ℂ) | u' + 1 => R' i j u' w) +
          (match w with | 0 => (0 : ℂ) | w' + 1 => z * R' i j u w')) =
        (Λ₂ - 2 * (j : ℂ)) * (if i + 1 = u ∧ j = w then 1 else 0) -
          z * (Λ₁ - 2 * (i : ℂ)) * (if i = u ∧ j + 1 = w then 1 else 0)) := fun i j u w ↦ by
    constructor
    · have hev : (fun ε : ℂ ↦ Rfn (i + 1) j u w ε +
            (((1 - ε)⁻¹ ^ 2) ^ i * (1 - ε) ^ Λ₁) * Rfn i (j + 1) u w ε) =ᶠ[𝓝 0]
          fun ε : ℂ ↦
            (match u with
              | 0 => (0 : ℂ)
              | u' + 1 => (((1 - ε)⁻¹ ^ 2) ^ w * (1 - ε) ^ Λ₂) * Rfn i j u' w ε) +
            (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => Rfn i j u w' ε) := by
        filter_upwards [hev_nz (i + j + 1)] with ε ⟨hq, hμ₁, hμ₂, hd⟩
        exact (rMatrixEntry_intertwine hq hμ₁ hμ₂ i j u w hd).1
      have hL : HasDerivAt (fun ε : ℂ ↦ Rfn (i + 1) j u w ε +
            (((1 - ε)⁻¹ ^ 2) ^ i * (1 - ε) ^ Λ₁) * Rfn i (j + 1) u w ε)
          (R' (i + 1) j u w +
            ((2 * (i : ℂ) - Λ₁) * Rfn i (j + 1) u w 0 + R' i (j + 1) u w)) 0 := by
        simpa using (hdiff (i + 1) j u w).fun_add
          ((hasDerivAt_one_sub_inv_sq_pow_mul_cpow i Λ₁).fun_mul (hdiff i (j + 1) u w))
      have hR : HasDerivAt (fun ε : ℂ ↦
            (match u with
              | 0 => (0 : ℂ)
              | u' + 1 => (((1 - ε)⁻¹ ^ 2) ^ w * (1 - ε) ^ Λ₂) * Rfn i j u' w ε) +
            (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => Rfn i j u w' ε))
          ((match u with
              | 0 => (0 : ℂ)
              | u' + 1 => (2 * (w : ℂ) - Λ₂) * Rfn i j u' w 0 + R' i j u' w) +
            (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => R' i j u w')) 0 := by
        refine HasDerivAt.fun_add ?_ ?_
        · rcases u with _ | u'
          · exact hasDerivAt_const 0 0
          · simpa using (hasDerivAt_one_sub_inv_sq_pow_mul_cpow w Λ₂).fun_mul (hdiff i j u' w)
        · rcases w with _ | w'
          · exact hasDerivAt_const 0 0
          · exact hdiff i j u w'
      have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
      rw [hval0] at heq
      have hterm : (match (generalizing := false) u with
            | 0 => (0 : ℂ)
            | u' + 1 => (2 * (w : ℂ) - Λ₂) * Rfn i j u' w 0 + R' i j u' w) =
          (2 * (j : ℂ) - Λ₂) * (if i + 1 = u ∧ j = w then 1 else 0) +
            (match (generalizing := false) u with | 0 => (0 : ℂ) | u' + 1 => R' i j u' w) := by
        rcases u with _ | u'
        · simp
        · dsimp only
          rw [hval0]
          by_cases h : i = u' ∧ j = w
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp [h]
      rw [hterm] at heq
      linear_combination heq
    · have hev : (fun ε : ℂ ↦ (((1 - ε)⁻¹ ^ 2) ^ j * (1 - ε) ^ Λ₂) * Rfn (i + 1) j u w ε +
            z * Rfn i (j + 1) u w ε) =ᶠ[𝓝 0]
          fun ε : ℂ ↦
            (match u with
              | 0 => (0 : ℂ)
              | u' + 1 => Rfn i j u' w ε) +
            (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => (z * (((1 - ε)⁻¹ ^ 2) ^ u * (1 - ε) ^ Λ₁)) * Rfn i j u w' ε) := by
        filter_upwards [hev_nz (i + j + 1)] with ε ⟨hq, hμ₁, hμ₂, hd⟩
        exact (rMatrixEntry_intertwine hq hμ₁ hμ₂ i j u w hd).2
      have hL : HasDerivAt (fun ε : ℂ ↦
            (((1 - ε)⁻¹ ^ 2) ^ j * (1 - ε) ^ Λ₂) * Rfn (i + 1) j u w ε +
            z * Rfn i (j + 1) u w ε)
          (((2 * (j : ℂ) - Λ₂) * Rfn (i + 1) j u w 0 + R' (i + 1) j u w) +
            z * R' i (j + 1) u w) 0 := by
        simpa using
          ((hasDerivAt_one_sub_inv_sq_pow_mul_cpow j Λ₂).fun_mul (hdiff (i + 1) j u w)).fun_add
            ((hdiff i (j + 1) u w).const_mul z)
      have hR : HasDerivAt (fun ε : ℂ ↦
            (match u with
              | 0 => (0 : ℂ)
              | u' + 1 => Rfn i j u' w ε) +
            (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => (z * (((1 - ε)⁻¹ ^ 2) ^ u * (1 - ε) ^ Λ₁)) * Rfn i j u w' ε))
          ((match u with
              | 0 => (0 : ℂ)
              | u' + 1 => R' i j u' w) +
            (match w with
              | 0 => (0 : ℂ)
              | w' + 1 => (z * (2 * (u : ℂ) - Λ₁)) * Rfn i j u w' 0 + z * R' i j u w')) 0 := by
        refine HasDerivAt.fun_add ?_ ?_
        · rcases u with _ | u'
          · exact hasDerivAt_const 0 0
          · exact hdiff i j u' w
        · rcases w with _ | w'
          · exact hasDerivAt_const 0 0
          · simpa [mul_assoc] using
              (((hasDerivAt_one_sub_inv_sq_pow_mul_cpow u Λ₁).const_mul z).fun_mul
                (hdiff i j u w'))
      have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
      rw [hval0] at heq
      have hterm : (match (generalizing := false) w with
            | 0 => (0 : ℂ)
            | w' + 1 => (z * (2 * (u : ℂ) - Λ₁)) * Rfn i j u w' 0 + z * R' i j u w') =
          z * (2 * (i : ℂ) - Λ₁) * (if i = u ∧ j + 1 = w then 1 else 0) +
            (match (generalizing := false) w with
              | 0 => (0 : ℂ)
              | w' + 1 => z * R' i j u w') := by
        rcases w with _ | w'
        · simp
        · dsimp only
          rw [hval0]
          by_cases h : i = u ∧ j = w'
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp [h]
      rw [hterm] at heq
      linear_combination heq
  have hD : ∀ s i j, i + j = s → ∀ u w,
      R' i j u w = 2 * classicalRMatrixEntry Λ₁ Λ₂ z i j u w := by
    intro s; induction s with
    | zero =>
      intro i j hij u w; obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      rw [hR'0, classicalRMatrixEntry, classicalRMatrix_vec_zero, map_zero, Finsupp.zero_apply,
        mul_zero]
    | succ s ih =>
      intro i j hij u w
      have hstep : ∀ i' j', i' + j' = s →
          R' (i' + 1) j' u w = 2 * classicalRMatrixEntry Λ₁ Λ₂ z (i' + 1) j' u w ∧
          R' i' (j' + 1) u w = 2 * classicalRMatrixEntry Λ₁ Λ₂ z i' (j' + 1) u w :=
        fun i' j' h' ↦ by
        have e1 := (hrel i' j' u w).1.trans
          (classicalRMatrixEntry_intertwine Λ₁ Λ₂ hz i' j' u w).1.symm
        have e2 := (hrel i' j' u w).2.trans
          (classicalRMatrixEntry_intertwine Λ₁ Λ₂ hz i' j' u w).2.symm
        have hsolve : R' (i' + 1) j' u w + R' i' (j' + 1) u w =
              2 * classicalRMatrixEntry Λ₁ Λ₂ z (i' + 1) j' u w +
                2 * classicalRMatrixEntry Λ₁ Λ₂ z i' (j' + 1) u w →
            R' (i' + 1) j' u w + z * R' i' (j' + 1) u w =
              2 * classicalRMatrixEntry Λ₁ Λ₂ z (i' + 1) j' u w +
                z * (2 * classicalRMatrixEntry Λ₁ Λ₂ z i' (j' + 1) u w) →
            R' (i' + 1) j' u w = 2 * classicalRMatrixEntry Λ₁ Λ₂ z (i' + 1) j' u w ∧
            R' i' (j' + 1) u w = 2 * classicalRMatrixEntry Λ₁ Λ₂ z i' (j' + 1) u w :=
          fun eq1 eq2 ↦ by
          have hd2 : (z - 1) *
              (R' i' (j' + 1) u w - 2 * classicalRMatrixEntry Λ₁ Λ₂ z i' (j' + 1) u w) = 0 := by
            linear_combination eq2 - eq1
          have h2 : R' i' (j' + 1) u w = 2 * classicalRMatrixEntry Λ₁ Λ₂ z i' (j' + 1) u w :=
            sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left (sub_ne_zero.mpr hz))
          exact ⟨by linear_combination eq1 - h2, h2⟩
        rcases u with _ | u' <;> rcases w with _ | w' <;> dsimp only at e1 e2
        · exact hsolve (by linear_combination e1) (by linear_combination e2)
        · rw [ih i' j' h' 0 w'] at e1 e2
          exact hsolve (by linear_combination e1) (by linear_combination e2)
        · rw [ih i' j' h' u' 0] at e1 e2
          exact hsolve (by linear_combination e1) (by linear_combination e2)
        · rw [ih i' j' h' u' (w' + 1), ih i' j' h' (u' + 1) w'] at e1 e2
          exact hsolve (by linear_combination e1) (by linear_combination e2)
      rcases i with _ | i'
      · rcases j with _ | j'
        · omega
        · exact (hstep 0 j' (by omega)).2
      · exact (hstep i' j (by omega)).1
  simpa [Rfn, hD (a + b) a b rfl c d] using hdiff a b c d

/-! #### Coordinate-Space Bounded Operator Representation of `rMatrixOnWeight` -/

/-- Bounded operator on `WeightIdx n r → ℂ` representing `R^{(a, b)}(x)` directly from
`rMatrixEntry` (requiring no nonzero parameter proofs). -/
noncomputable def rMatrixOnWeightCLM (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (r : ℕ)
    (a b : Fin n) (_hab : a ≠ b) (x : ℂ) :
    (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
  Module.End.toContinuousLinearMap (WeightIdx n r → ℂ)
    { toFun := fun v idx' ↦ ∑ idx : WeightIdx n r, v idx *
        (if ∀ j : Fin n, j ≠ a → j ≠ b → idx.1 j = idx'.1 j then
          rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b) else 0)
      map_add' := fun u v ↦ by ext idx'; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext idx'
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }

private theorem rMatrixOnWeightCLM_apply_single (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (r : ℕ)
    (a b : Fin n) (hab : a ≠ b) (x : ℂ) (idx idx' : WeightIdx n r) :
    rMatrixOnWeightCLM q μ r a b hab x (Pi.single idx (1 : ℂ)) idx' =
      if ∀ j : Fin n, j ≠ a → j ≠ b → idx.1 j = idx'.1 j then
        rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b) else 0 := by
  change (∑ u : WeightIdx n r, (Pi.single idx (1 : ℂ) : WeightIdx n r → ℂ) u * _) = _
  rw [Finset.sum_eq_single idx]
  · simp
  · intro u _ hui; simp [Pi.single_eq_of_ne hui]
  · intro h; exact absurd (Finset.mem_univ idx) h

private theorem basis_repr_twoSiteSum {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (WeightIdx n r) ℂ V) {a b : Fin n} (hab : a ≠ b) (M : ℕ → ℕ → ℂ)
    (idx idx' : WeightIdx n r) :
    B.repr (∑ c ∈ (Finset.range (idx.1 a + idx.1 b + 1)).attach,
        M c.1 (idx.1 a + idx.1 b - c.1) •
          B ⟨Function.update (Function.update idx.1 a c.1) b (idx.1 a + idx.1 b - c.1),
            (sum_update_pair_nat idx.1 hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp c.2))).trans
              idx.2⟩) idx' =
      if ∀ j : Fin n, j ≠ a → j ≠ b → idx.1 j = idx'.1 j then M (idx'.1 a) (idx'.1 b) else 0 := by
  rw [← Module.Basis.coord_apply, map_sum]
  simp only [Module.Basis.coord_apply, map_smul, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hother
  · have hsum_ab : idx'.1 a + idx'.1 b = idx.1 a + idx.1 b := by
      have ha1 := Finset.add_sum_erase Finset.univ idx.1 (Finset.mem_univ a)
      have hb1 := Finset.add_sum_erase (Finset.univ.erase a) idx.1
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
      have ha2 := Finset.add_sum_erase Finset.univ idx'.1 (Finset.mem_univ a)
      have hb2 := Finset.add_sum_erase (Finset.univ.erase a) idx'.1
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
      have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, idx.1 j =
          ∑ j ∈ (Finset.univ.erase a).erase b, idx'.1 j :=
        Finset.sum_congr rfl fun j hj ↦
          hother j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
      have h1 := idx.2; have h2 := idx'.2; omega
    rw [Finset.sum_eq_single ⟨idx'.1 a, Finset.mem_range.mpr (by omega)⟩]
    · have heq : (⟨Function.update (Function.update idx.1 a (idx'.1 a)) b
          (idx.1 a + idx.1 b - idx'.1 a),
          (sum_update_pair_nat idx.1 hab (by omega)).trans idx.2⟩ : WeightIdx n r) = idx' := by
        apply Subtype.ext; ext j
        by_cases hjb : j = b
        · subst hjb; simp; omega
        · by_cases hja : j = a
          · subst hja; simp [Function.update_of_ne hab]
          · simp [Function.update_of_ne hjb, Function.update_of_ne hja, hother j hja hjb]
      rw [ite_eq_left heq]; congr 1; dsimp only; omega
    · intro c _ hne; refine ite_eq_right fun heq ↦ hne (Subtype.ext ?_)
      simpa [Function.update_of_ne hab] using congrFun (congrArg Subtype.val heq) a
    · intro hna; exact absurd (Finset.mem_attach _ _) hna
  · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun heq ↦ hother fun j hja hjb ↦ by
      simpa [Function.update_of_ne hjb, Function.update_of_ne hja] using
        congrFun (congrArg Subtype.val heq) j

private theorem classicalRMatrixOnWeight_entry {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ)
    (a b : Fin n) (hab : a ≠ b) (z : ℂ) (idx idx' : WeightIdx n r) :
    classicalEndToCLM Λ r (classicalRMatrixOnWeight Λ r a b hab z) (Pi.single idx 1) idx' =
      if ∀ j : Fin n, j ≠ a → j ≠ b → idx.1 j = idx'.1 j then
        classicalRMatrixEntry (Λ a) (Λ b) z (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b) else 0 := by
  rw [classicalEndToCLM_apply_single, classicalRMatrixOnWeight_basis_apply]
  exact basis_repr_twoSiteSum (classicalWeightSpaceBasis Λ r) hab _ idx idx'

/-- Agreement between `quantumEndToCLM (rMatrixOnWeight ...)` and `rMatrixOnWeightCLM`. -/
theorem quantumEndToCLM_rMatrixOnWeight {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a b : Fin n) (hab : a ≠ b) (x : ℂ) :
    quantumEndToCLM hq hμ r (rMatrixOnWeight hq hμ r a b hab x) =
      rMatrixOnWeightCLM q μ r a b hab x := by
  ext v idx'
  have hv : v = ∑ idx : WeightIdx n r, v idx • Pi.single idx (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1; rw [rMatrixOnWeightCLM_apply_single, quantumEndToCLM_apply_single]
  have hrw : rMatrixOnWeight hq hμ r a b hab x (weightSpaceBasis hq hμ r idx) =
      ∑ c ∈ (Finset.range (idx.1 a + idx.1 b + 1)).attach,
        rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) c.1 (idx.1 a + idx.1 b - c.1) •
          weightSpaceBasis hq hμ r ⟨Function.update (Function.update idx.1 a c.1) b
            (idx.1 a + idx.1 b - c.1),
            (sum_update_pair_nat idx.1 hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp c.2))).trans
              idx.2⟩ := by
    apply Subtype.ext; rw [rMatrixOnWeight_basis_apply, Submodule.coe_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun c _ ↦ by simp
  rw [hrw]
  exact basis_repr_twoSiteSum (weightSpaceBasis hq hμ r) hab _ idx idx'

private theorem hasDerivAt_clm_of_entries {n r : ℕ}
    {F : ℂ → (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ)}
    {F' : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ)}
    (h : ∀ idx idx', HasDerivAt (fun ε ↦ F ε (Pi.single idx (1 : ℂ)) idx')
      (F' (Pi.single idx (1 : ℂ)) idx') 0) : HasDerivAt F F' 0 := by
  let E (idx idx' : WeightIdx n r) : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
    Module.End.toContinuousLinearMap (WeightIdx n r → ℂ)
      { toFun := fun v ↦ v idx • Pi.single idx' (1 : ℂ)
        map_add' := fun u v ↦ by simp [add_smul]
        map_smul' := fun c v ↦ by simp [smul_smul] }
  have hexp : ∀ T : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ),
      T = ∑ idx : WeightIdx n r, ∑ idx' : WeightIdx n r,
        (T (Pi.single idx (1 : ℂ)) idx') • E idx idx' := fun T ↦ by
    ext v j
    have hv : v = ∑ idx : WeightIdx n r, v idx • Pi.single idx (1 : ℂ) := by
      ext u; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, map_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · dsimp only [E]
      change v idx * T (Pi.single idx (1 : ℂ)) j =
        T (Pi.single idx (1 : ℂ)) j * (v idx * (Pi.single j (1 : ℂ) : WeightIdx n r → ℂ) j)
      simp [mul_comm]
    · intro idx' _ hne
      dsimp only [E]
      change T (Pi.single idx (1 : ℂ)) idx' *
        (v idx * (Pi.single idx' (1 : ℂ) : WeightIdx n r → ℂ) j) = 0
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hna; exact absurd (Finset.mem_univ j) hna
  have hF : F = fun ε ↦ ∑ idx : WeightIdx n r, ∑ idx' : WeightIdx n r,
      (F ε (Pi.single idx (1 : ℂ)) idx') • E idx idx' := funext fun ε ↦ hexp (F ε)
  rw [hF, hexp F']
  exact HasDerivAt.fun_sum fun idx _ ↦ HasDerivAt.fun_sum fun idx' _ ↦
    (h idx idx').smul_const (E idx idx')

theorem rMatrixOnWeightCLM_one_one {n : ℕ} (r : ℕ) (a b : Fin n) (hab : a ≠ b)
    {z : ℂ} (hz : z ≠ 1) : rMatrixOnWeightCLM 1 (fun _ ↦ 1) r a b hab z = 1 := by
  ext v idx'
  have hv : v = ∑ idx : WeightIdx n r, v idx • Pi.single idx (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, rMatrixOnWeightCLM_apply_single,
    rMatrixEntry_one_one_one hz, one_apply_eq_self]
  rw [Finset.sum_eq_single idx']
  · simp
  · intro idx _ hne
    have h0 : (if ∀ j : Fin n, j ≠ a → j ≠ b → idx.1 j = idx'.1 j then
        (if idx.1 a = idx'.1 a ∧ idx.1 b = idx'.1 b then (1 : ℂ) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; apply hne; apply Subtype.ext; ext j
        by_cases hja : j = a
        · subst hja; exact h2.1
        · by_cases hjb : j = b
          · subst hjb; exact h2.2
          · exact h1 j hja hjb
      · rfl
      · rfl
    rw [h0, mul_zero]
  · intro hna; exact absurd (Finset.mem_univ idx') hna

/-- Operator-level semiclassical expansion
`R^{(a, b)}(z; 1 - ε) = 1 + 2 ε Ω^{(a, b)}(z) + O(ε^2)` on `WeightIdx n r → ℂ`
(Appendix A.4, L2287). -/
theorem hasDerivAt_rMatrixOnWeightCLM_one_sub {n : ℕ} (Λ : Fin n → ℂ) (r : ℕ)
    (a b : Fin n) (hab : a ≠ b) {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt
      (fun ε : ℂ ↦ rMatrixOnWeightCLM (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) r a b hab z)
      ((2 : ℂ) • classicalEndToCLM Λ r (classicalRMatrixOnWeight Λ r a b hab z)) 0 := by
  refine hasDerivAt_clm_of_entries fun idx idx' ↦ ?_
  simp only [rMatrixOnWeightCLM_apply_single, smul_apply, Pi.smul_apply,
    smul_eq_mul, classicalRMatrixOnWeight_entry]
  split_ifs with hother
  · exact hasDerivAt_rMatrixEntry_one_sub (Λ a) (Λ b) hz (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b)
  · rw [mul_zero]; exact hasDerivAt_const 0 0

end

end Papers.arxiv_2609_17742
