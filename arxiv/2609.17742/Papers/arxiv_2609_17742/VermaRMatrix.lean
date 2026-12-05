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

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.QuantumGroups.UqSl2.Basic
public import TauCeti.QuantumGroups.UqSl2.Verma.Basic

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Verma-Module Tensor Products and the Trigonometric R-Matrix

This module formalizes the tensor product of `U_q(sl_2)` Verma modules, its internal direct-sum
weight decomposition, the binary trigonometric `R`-matrix `R_{\Lambda_1, \Lambda_2}(x)` defined by
its intertwining relations and highest-weight normalization, its Laurent-polynomial numerator
structure, and its embedding `R^{(a, b)}(x)` into the `n`-fold tensor product and weight subspaces.

All results are built directly on the canonical `TauCeti.UqSl2`, `TauCeti.UqSl2.VermaModule`,
and `PiTensorProduct` carriers under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open TensorProduct
open TauCeti.UqSl2 (VermaModule)
open TauCeti.UqSl2.VermaModule (vec)

/-! ### Part 1: Tensor Product of Verma Modules and Weight Subspaces -/

/-- Index set of `n`-tuples of natural numbers with total sum `r`. -/
abbrev WeightIdx (n r : ℕ) : Type := { rv : Fin n → ℕ // ∑ j : Fin n, rv j = r }

/-- Computable `Fintype` instance on `WeightIdx n r`. -/
scoped instance instFintypeWeightIdx (n r : ℕ) : Fintype (WeightIdx n r) :=
  Fintype.ofEquiv { f : Fin n → Fin (r + 1) // ∑ j : Fin n, (f j : ℕ) = r }
    { toFun := fun f ↦ ⟨fun j ↦ (f.1 j : ℕ), f.2⟩
      invFun := fun idx ↦ ⟨fun j ↦ ⟨idx.1 j, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans idx.2.le)⟩,
        idx.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Equivalence between `Fin n` and weight-one indices `WeightIdx n 1`. -/
noncomputable def finEquivWeightIdxOne (n : ℕ) : Fin n ≃ WeightIdx n 1 :=
  Equiv.ofBijective (fun i : Fin n ↦ ⟨Pi.single i 1, by simp⟩)
    ⟨fun i j h ↦ by
      have h' := congrFun (congrArg Subtype.val h) i
      by_contra hij; simp [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h',
     fun idx ↦ by
      have hsum : ∑ j : Fin n, idx.1 j = 1 := idx.2
      have ⟨i, hi⟩ : ∃ i : Fin n, idx.1 i ≠ 0 := by
        by_contra hall; push Not at hall
        have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hall j; omega
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
      have hrest : ∑ j ∈ Finset.univ.erase i, idx.1 j = 0 := by
        have := Finset.add_sum_erase Finset.univ idx.1 (Finset.mem_univ i); omega
      refine ⟨i, Subtype.ext (funext fun j ↦ ?_)⟩
      by_cases hji : j = i
      · subst hji; simp [show idx.1 j = 1 by omega]
      · simp [Pi.single_eq_of_ne hji,
          (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]⟩

@[simp]
theorem finEquivWeightIdxOne_apply (n : ℕ) (i : Fin n) :
    (finEquivWeightIdxOne n i).1 = Pi.single i 1 := by rfl

/-- The `n`-fold tensor product of `U_q(sl_2)` Verma modules with highest-weight parameters `μ`. -/
abbrev VermaTensor (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) : Type := ⨂[ℂ] j : Fin n, VermaModule q (μ j)

/-- Pure-tensor basis vector `f^{r_1} v_{\Lambda_1} ⊗ ⋯ ⊗ f^{r_n} v_{\Lambda_n}`. -/
def vermaTensorVec (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (rv : Fin n → ℕ) : VermaTensor q μ :=
  PiTensorProduct.tprod ℂ (fun j ↦ vec q (μ j) (rv j))

theorem vermaTensorVec_def (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (rv : Fin n → ℕ) :
    vermaTensorVec q μ rv = PiTensorProduct.tprod ℂ (fun j ↦ vec q (μ j) (rv j)) := by rfl

/-- The weight subspace of total degree `r` in the `n`-fold Verma tensor product. -/
def WeightSpace (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (r : ℕ) : Submodule ℂ (VermaTensor q μ) :=
  Submodule.span ℂ (Set.range fun idx : WeightIdx n r ↦ vermaTensorVec q μ idx.1)

theorem WeightSpace_def (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (r : ℕ) :
    WeightSpace q μ r =
      Submodule.span ℂ (Set.range fun idx : WeightIdx n r ↦ vermaTensorVec q μ idx.1) := by rfl

section VermaTensorBasis
variable {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}

theorem vermaTensorVec_mem_weightSpace {r : ℕ} {rv : Fin n → ℕ} (hr : ∑ j, rv j = r) :
    vermaTensorVec q μ rv ∈ WeightSpace q μ r := by
  rw [WeightSpace_def]; exact Submodule.subset_span ⟨⟨rv, hr⟩, rfl⟩

/-- The canonical basis of the `n`-fold tensor product of Verma modules. -/
noncomputable def vermaTensorBasis (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) :
    Module.Basis (Fin n → ℕ) ℂ (VermaTensor q μ) :=
  Basis.piTensorProduct (fun j ↦ VermaModule.basis hq (hμ j))

theorem vermaTensorBasis_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) :
    vermaTensorBasis hq hμ =
      Basis.piTensorProduct (fun j ↦ VermaModule.basis hq (hμ j)) := by rfl

@[simp]
theorem vermaTensorBasis_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (rv : Fin n → ℕ) :
    vermaTensorBasis hq hμ rv = vermaTensorVec q μ rv := by
  simp [vermaTensorBasis, vermaTensorVec, Basis.piTensorProduct_apply, VermaModule.coe_basis]

/-- Linear independence of the pure-tensor vectors `vermaTensorVec q μ`. -/
theorem vermaTensorVec_linearIndependent (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) :
    LinearIndependent ℂ (vermaTensorVec q μ) := by
  rw [show vermaTensorVec q μ = ⇑(vermaTensorBasis hq hμ) from
    funext fun rv ↦ (vermaTensorBasis_apply hq hμ rv).symm]
  exact (vermaTensorBasis hq hμ).linearIndependent

/-- Canonical basis of `WeightSpace q μ r` indexed by `WeightIdx n r`. -/
noncomputable def weightSpaceBasis (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) :
    Module.Basis (WeightIdx n r) ℂ (WeightSpace q μ r) :=
  (Module.Basis.span
    ((vermaTensorVec_linearIndependent hq hμ).comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (WeightSpace_def q μ r).symm)

theorem weightSpaceBasis_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) :
    weightSpaceBasis hq hμ r = (Module.Basis.span
      ((vermaTensorVec_linearIndependent hq hμ).comp Subtype.val Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ (WeightSpace_def q μ r).symm) := by rfl

@[simp]
theorem weightSpaceBasis_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (idx : WeightIdx n r) :
    (weightSpaceBasis hq hμ r idx : VermaTensor q μ) = vermaTensorVec q μ idx.1 := by
  simp [weightSpaceBasis]

/-- Internal direct-sum weight decomposition of the `n`-fold Verma tensor product. -/
theorem weightSpace_directSum (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) :
    DirectSum.IsInternal (WeightSpace q μ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun r ↦ Submodule.disjoint_def.mpr fun v hvr hvne ↦ ?_, ?_⟩
  · have hspan : ∀ s w, w ∈ WeightSpace q μ s → ∀ rv, ∑ j, rv j ≠ s →
        (vermaTensorBasis hq hμ).repr w rv = 0 := fun s w hws ↦ by
      rw [WeightSpace_def] at hws
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 rv hne ↦ by simp [h1 rv hne, h2 rv hne])
        (fun _ _ _ h1 rv hne ↦ by simp [h1 rv hne]) hws
      rintro _ ⟨idx, rfl⟩ rv hne; dsimp only
      rw [← vermaTensorBasis_apply hq hμ idx.1, Module.Basis.repr_self, Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ idx.2) hne
    apply (vermaTensorBasis hq hμ).repr.injective; ext rv
    by_cases hr : ∑ j, rv j = r
    · exact (iSup₂_le fun s hsr w hw ↦ hspan s w hw rv (by omega) :
        ⨆ s ≠ r, WeightSpace q μ s ≤ LinearMap.ker ((vermaTensorBasis hq hμ).coord rv)) hvne
    · exact hspan r v hvr rv hr
  · rw [eq_top_iff, ← (vermaTensorBasis hq hμ).span_eq, Submodule.span_le]
    rintro _ ⟨rv, rfl⟩; rw [vermaTensorBasis_apply]
    exact Submodule.mem_iSup_of_mem (∑ j, rv j) (vermaTensorVec_mem_weightSpace rfl)

/-- The weight-one subspace has complex dimension `n`. -/
theorem finrank_weightSpace_one (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) :
    Module.finrank ℂ (WeightSpace q μ 1) = n := by
  rw [Module.finrank_eq_card_basis (weightSpaceBasis hq hμ 1),
    ← Fintype.card_congr (finEquivWeightIdxOne n), Fintype.card_fin]
end VermaTensorBasis

/-! ### Part 2: Binary Trigonometric R-Matrix on `M_{μ₁} ⊗ M_{μ₂}` -/
/-- Binary tensor product of two `U_q(sl_2)` Verma modules. -/
abbrev VermaPair (q μ₁ μ₂ : ℂ) : Type := VermaModule q μ₁ ⊗[ℂ] VermaModule q μ₂
/-- The weight subspace of total degree `r` in `M_{μ₁} ⊗ M_{μ₂}`. -/
def vermaPairWeightSubspace (q μ₁ μ₂ : ℂ) (r : ℕ) : Submodule ℂ (VermaPair q μ₁ μ₂) :=
  Submodule.span ℂ
    (Set.range fun p : { p : ℕ × ℕ // p.1 + p.2 = r } ↦ vec q μ₁ p.1.1 ⊗ₜ[ℂ] vec q μ₂ p.1.2)
theorem vermaPairWeightSubspace_def (q μ₁ μ₂ : ℂ) (r : ℕ) :
    vermaPairWeightSubspace q μ₁ μ₂ r = Submodule.span ℂ
      (Set.range fun p : { p : ℕ × ℕ // p.1 + p.2 = r } ↦
        vec q μ₁ p.1.1 ⊗ₜ[ℂ] vec q μ₂ p.1.2) := by rfl
theorem tmul_mem_vermaPairWeightSubspace {q μ₁ μ₂ : ℂ} {a b r : ℕ} (h : a + b = r) :
    vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b ∈ vermaPairWeightSubspace q μ₁ μ₂ r := by
  rw [vermaPairWeightSubspace_def]; exact Submodule.subset_span ⟨⟨(a, b), h⟩, rfl⟩
/-- Canonical `ℕ × ℕ`-indexed basis of `M_{μ₁} ⊗ M_{μ₂}`. -/
noncomputable def vermaPairBasis {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    Module.Basis (ℕ × ℕ) ℂ (VermaPair q μ₁ μ₂) :=
  (VermaModule.basis hq hμ₁).tensorProduct (VermaModule.basis hq hμ₂)
theorem vermaPairBasis_def {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    vermaPairBasis hq hμ₁ hμ₂ =
      (VermaModule.basis hq hμ₁).tensorProduct (VermaModule.basis hq hμ₂) := by rfl

@[simp]
theorem vermaPairBasis_apply {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (a b : ℕ) :
    vermaPairBasis hq hμ₁ hμ₂ (a, b) = vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b := by
  simp [vermaPairBasis, Module.Basis.tensorProduct_apply, VermaModule.coe_basis]

/-- Extensionality for linear maps out of `M_{μ₁} ⊗ M_{μ₂}` checked on pure basis tensors. -/
theorem vermaPair_linearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {q μ₁ μ₂ : ℂ} {L₁ L₂ : VermaPair q μ₁ μ₂ →ₗ[ℂ] M}
    (h : ∀ a b : ℕ, L₁ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = L₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) :
    L₁ = L₂ := by
  apply TensorProduct.ext'; intro v w
  have hv : v ∈ Submodule.span ℂ (Set.range (vec q μ₁)) :=
    VermaModule.span_vec_eq_top (q := q) (μ := μ₁) ▸ trivial
  have hw : w ∈ Submodule.span ℂ (Set.range (vec q μ₂)) :=
    VermaModule.span_vec_eq_top (q := q) (μ := μ₂) ▸ trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [add_tmul, ha, hb]) (fun _ _ _ ha ↦ by simp [smul_tmul, ha]) hv
  rintro _ ⟨a, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by simp [tmul_add, h1, h2]) (fun _ _ _ h1 ↦ by simp [tmul_smul, h1]) hw
  rintro _ ⟨b, rfl⟩; exact h a b

private def lsmulF (q μ : ℂ) : Module.End ℂ (VermaModule q μ) :=
  Algebra.lsmul ℂ ℂ (VermaModule q μ) (TauCeti.UqSl2.f q)

private def lsmulK (q μ : ℂ) : Module.End ℂ (VermaModule q μ) :=
  Algebra.lsmul ℂ ℂ (VermaModule q μ) (TauCeti.UqSl2.k q)

/-- The operator `f ⊗ 1 + q^h ⊗ f` on `M_{μ₁} ⊗ M_{μ₂}`. -/
def opX1 (q μ₁ μ₂ : ℂ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  TensorProduct.map (lsmulF q μ₁) LinearMap.id + TensorProduct.map (lsmulK q μ₁) (lsmulF q μ₂)

/-- The operator `f ⊗ q^h + 1 ⊗ f` on `M_{μ₁} ⊗ M_{μ₂}`. -/
def opY1 (q μ₁ μ₂ : ℂ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  TensorProduct.map (lsmulF q μ₁) (lsmulK q μ₂) + TensorProduct.map LinearMap.id (lsmulF q μ₂)

/-- The operator `f ⊗ q^h + x • (1 ⊗ f)` on `M_{μ₁} ⊗ M_{μ₂}`. -/
def opX2 (q μ₁ μ₂ x : ℂ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  TensorProduct.map (lsmulF q μ₁) (lsmulK q μ₂) + x • TensorProduct.map LinearMap.id (lsmulF q μ₂)

/-- The operator `f ⊗ 1 + x • (q^h ⊗ f)` on `M_{μ₁} ⊗ M_{μ₂}`. -/
def opY2 (q μ₁ μ₂ x : ℂ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  TensorProduct.map (lsmulF q μ₁) LinearMap.id + x • TensorProduct.map (lsmulK q μ₁) (lsmulF q μ₂)

theorem opX1_def (q μ₁ μ₂ : ℂ) : opX1 q μ₁ μ₂ =
    TensorProduct.map (Algebra.lsmul ℂ ℂ (VermaModule q μ₁) (TauCeti.UqSl2.f q)) LinearMap.id +
      TensorProduct.map (Algebra.lsmul ℂ ℂ (VermaModule q μ₁) (TauCeti.UqSl2.k q))
        (Algebra.lsmul ℂ ℂ (VermaModule q μ₂) (TauCeti.UqSl2.f q)) := by rfl

theorem opY1_def (q μ₁ μ₂ : ℂ) : opY1 q μ₁ μ₂ =
    TensorProduct.map (Algebra.lsmul ℂ ℂ (VermaModule q μ₁) (TauCeti.UqSl2.f q))
      (Algebra.lsmul ℂ ℂ (VermaModule q μ₂) (TauCeti.UqSl2.k q)) +
      TensorProduct.map LinearMap.id
        (Algebra.lsmul ℂ ℂ (VermaModule q μ₂) (TauCeti.UqSl2.f q)) := by rfl

theorem opX2_def (q μ₁ μ₂ x : ℂ) : opX2 q μ₁ μ₂ x =
    TensorProduct.map (Algebra.lsmul ℂ ℂ (VermaModule q μ₁) (TauCeti.UqSl2.f q))
      (Algebra.lsmul ℂ ℂ (VermaModule q μ₂) (TauCeti.UqSl2.k q)) +
      x • TensorProduct.map LinearMap.id
        (Algebra.lsmul ℂ ℂ (VermaModule q μ₂) (TauCeti.UqSl2.f q)) := by rfl

theorem opY2_def (q μ₁ μ₂ x : ℂ) : opY2 q μ₁ μ₂ x =
    TensorProduct.map (Algebra.lsmul ℂ ℂ (VermaModule q μ₁) (TauCeti.UqSl2.f q)) LinearMap.id +
      x • TensorProduct.map (Algebra.lsmul ℂ ℂ (VermaModule q μ₁) (TauCeti.UqSl2.k q))
        (Algebra.lsmul ℂ ℂ (VermaModule q μ₂) (TauCeti.UqSl2.f q)) := by rfl

@[simp]
theorem opX1_tmul (q μ₁ μ₂ : ℂ) (a b : ℕ) :
    opX1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b +
        ((q⁻¹ ^ 2) ^ a * μ₁) • (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) := by
  simp [opX1, lsmulF, lsmulK, smul_tmul']

@[simp]
theorem opY1_tmul (q μ₁ μ₂ : ℂ) (a b : ℕ) :
    opY1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      ((q⁻¹ ^ 2) ^ b * μ₂) • (vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b) +
        vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1) := by
  simp [opY1, lsmulF, lsmulK, tmul_smul]

@[simp]
theorem opX2_tmul (q μ₁ μ₂ x : ℂ) (a b : ℕ) :
    opX2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      ((q⁻¹ ^ 2) ^ b * μ₂) • (vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b) +
        x • (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) := by
  simp [opX2, lsmulF, lsmulK, tmul_smul]

@[simp]
theorem opY2_tmul (q μ₁ μ₂ x : ℂ) (a b : ℕ) :
    opY2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b +
        (x * ((q⁻¹ ^ 2) ^ a * μ₁)) • (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) := by
  simp [opY2, lsmulF, lsmulK, smul_tmul', smul_smul]

/-- Commutativity of the right-hand intertwining operators `opY1` and `opY2`. -/
theorem opY1_comp_opY2 (q μ₁ μ₂ x : ℂ) :
    opY1 q μ₁ μ₂ ∘ₗ opY2 q μ₁ μ₂ x = opY2 q μ₁ μ₂ x ∘ₗ opY1 q μ₁ μ₂ := by
  apply vermaPair_linearMap_ext; intro a b
  simp only [LinearMap.comp_apply, opY1_tmul, opY2_tmul, map_add, map_smul, smul_add, smul_smul]
  rw [show x * ((q⁻¹ ^ 2) ^ a * μ₁) * ((q⁻¹ ^ 2) ^ (b + 1) * μ₂) =
    (q⁻¹ ^ 2) ^ b * μ₂ * (x * ((q⁻¹ ^ 2) ^ (a + 1) * μ₁)) by ring]; module

/-- Commutativity of the left-hand intertwining operators `opX1` and `opX2`. -/
theorem opX1_comp_opX2 (q μ₁ μ₂ x : ℂ) :
    opX1 q μ₁ μ₂ ∘ₗ opX2 q μ₁ μ₂ x = opX2 q μ₁ μ₂ x ∘ₗ opX1 q μ₁ μ₂ := by
  apply vermaPair_linearMap_ext; intro a b
  simp only [LinearMap.comp_apply, opX1_tmul, opX2_tmul, map_add, map_smul, smul_add, smul_smul]
  rw [show (q⁻¹ ^ 2) ^ b * μ₂ * ((q⁻¹ ^ 2) ^ (a + 1) * μ₁) =
    (q⁻¹ ^ 2) ^ a * μ₁ * ((q⁻¹ ^ 2) ^ (b + 1) * μ₂) by ring]; module

/-- Scalar denominator `∏_{s=0}^{r-1} (μ₁ μ₂ - q^{2s} x)` of the trigonometric `R`-matrix. -/
def rMatrixDenom (q μ₁ μ₂ x : ℂ) (r : ℕ) : ℂ :=
  ∏ s ∈ Finset.range r, (μ₁ * μ₂ - (q ^ 2) ^ s * x)

theorem rMatrixDenom_def (q μ₁ μ₂ x : ℂ) (r : ℕ) :
    rMatrixDenom q μ₁ μ₂ x r = ∏ s ∈ Finset.range r, (μ₁ * μ₂ - (q ^ 2) ^ s * x) := by rfl

@[simp]
theorem rMatrixDenom_zero (q μ₁ μ₂ x : ℂ) : rMatrixDenom q μ₁ μ₂ x 0 = 1 := by simp [rMatrixDenom]

theorem rMatrixDenom_succ (q μ₁ μ₂ x : ℂ) (r : ℕ) :
    rMatrixDenom q μ₁ μ₂ x (r + 1) = rMatrixDenom q μ₁ μ₂ x r * (μ₁ * μ₂ - (q ^ 2) ^ r * x) := by
  simp [rMatrixDenom, Finset.prod_range_succ]

theorem rMatrixDenom_ne_zero_iff (q μ₁ μ₂ x : ℂ) (r : ℕ) :
    rMatrixDenom q μ₁ μ₂ x r ≠ 0 ↔ ∀ s < r, μ₁ * μ₂ - (q ^ 2) ^ s * x ≠ 0 := by
  simp [rMatrixDenom, Finset.prod_ne_zero_iff]

theorem rMatrixDenom_ne_zero_of_le {q μ₁ μ₂ x : ℂ} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (hd : rMatrixDenom q μ₁ μ₂ x r₂ ≠ 0) : rMatrixDenom q μ₁ μ₂ x r₁ ≠ 0 :=
  (rMatrixDenom_ne_zero_iff ..).mpr fun s hs ↦
    (rMatrixDenom_ne_zero_iff ..).mp hd s (lt_of_lt_of_le hs h)

private def rFactorA (q μ₁ μ₂ x : ℂ) (j : ℕ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  ((q ^ 2) ^ j * x) • opY1 q μ₁ μ₂ - μ₁ • opY2 q μ₁ μ₂ x

private def rFactorB (q μ₁ μ₂ x : ℂ) (l : ℕ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  μ₂ • opY1 q μ₁ μ₂ - (q ^ 2) ^ l • opY2 q μ₁ μ₂ x

private def rFactorAProd (q μ₁ μ₂ x : ℂ) : ℕ → Module.End ℂ (VermaPair q μ₁ μ₂)
  | 0 => 1 | a + 1 => rFactorA q μ₁ μ₂ x a * rFactorAProd q μ₁ μ₂ x a

private def rFactorBProd (q μ₁ μ₂ x : ℂ) : ℕ → Module.End ℂ (VermaPair q μ₁ μ₂)
  | 0 => 1 | b + 1 => rFactorB q μ₁ μ₂ x b * rFactorBProd q μ₁ μ₂ x b

private theorem commute_rFactorAProd_rFactorB (q μ₁ μ₂ x : ℂ) (a l : ℕ) :
    Commute (rFactorAProd q μ₁ μ₂ x a) (rFactorB q μ₁ μ₂ x l) := by
  have hc : Commute (opY1 q μ₁ μ₂) (opY2 q μ₁ μ₂ x) := opY1_comp_opY2 q μ₁ μ₂ x
  have hAB : ∀ j, Commute (rFactorA q μ₁ μ₂ x j) (rFactorB q μ₁ μ₂ x l) := fun j ↦
    (((Commute.refl _).smul_left _ |>.smul_right _).sub_right ((hc.smul_left _).smul_right _))
      |>.sub_left (((hc.symm.smul_left _).smul_right _).sub_right
        ((Commute.refl _).smul_left _ |>.smul_right _))
  induction a with
  | zero => exact Commute.one_left _
  | succ a ih => exact (hAB a).mul_left ih

/-- Numerator vector of `R(x)(v_a ⊗ w_b)` before dividing by `rMatrixDenom q μ₁ μ₂ x (a + b)`. -/
def rMatrixNumVec (q μ₁ μ₂ x : ℂ) (a b : ℕ) : VermaPair q μ₁ μ₂ :=
  ((-1 : ℂ) ^ a * (q ^ 2) ^ (a * b)) •
    (rFactorAProd q μ₁ μ₂ x a * rFactorBProd q μ₁ μ₂ x b) (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0)

@[simp]
theorem rMatrixNumVec_zero_zero (q μ₁ μ₂ x : ℂ) :
    rMatrixNumVec q μ₁ μ₂ x 0 0 = vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0 := by
  simp [rMatrixNumVec, rFactorAProd, rFactorBProd]

theorem rMatrixNumVec_succ_left (q μ₁ μ₂ x : ℂ) (a b : ℕ) :
    rMatrixNumVec q μ₁ μ₂ x (a + 1) b = (-(q ^ 2) ^ b) •
      (((q ^ 2) ^ a * x) • opY1 q μ₁ μ₂ (rMatrixNumVec q μ₁ μ₂ x a b) -
        μ₁ • opY2 q μ₁ μ₂ x (rMatrixNumVec q μ₁ μ₂ x a b)) := by
  change ((-1 : ℂ) ^ (a + 1) * (q ^ 2) ^ ((a + 1) * b)) •
      (rFactorA q μ₁ μ₂ x a * rFactorAProd q μ₁ μ₂ x a * rFactorBProd q μ₁ μ₂ x b) _ =
    (-(q ^ 2) ^ b) • rFactorA q μ₁ μ₂ x a (rMatrixNumVec q μ₁ μ₂ x a b)
  simp only [rMatrixNumVec, map_smul, smul_smul, mul_assoc, mul_apply_eq_comp]
  congr 1; rw [pow_succ, Nat.add_mul, one_mul, pow_add]; ring

theorem rMatrixNumVec_succ_right (q μ₁ μ₂ x : ℂ) (a b : ℕ) :
    rMatrixNumVec q μ₁ μ₂ x a (b + 1) = (q ^ 2) ^ a •
      (μ₂ • opY1 q μ₁ μ₂ (rMatrixNumVec q μ₁ μ₂ x a b) -
        (q ^ 2) ^ b • opY2 q μ₁ μ₂ x (rMatrixNumVec q μ₁ μ₂ x a b)) := by
  have hcomm := (commute_rFactorAProd_rFactorB q μ₁ μ₂ x a b).eq
  change ((-1 : ℂ) ^ a * (q ^ 2) ^ (a * (b + 1))) •
      (rFactorAProd q μ₁ μ₂ x a * (rFactorB q μ₁ μ₂ x b * rFactorBProd q μ₁ μ₂ x b)) _ =
    (q ^ 2) ^ a • rFactorB q μ₁ μ₂ x b (rMatrixNumVec q μ₁ μ₂ x a b)
  simp only [rMatrixNumVec, map_smul, smul_smul]
  rw [← mul_assoc, hcomm, mul_assoc, mul_apply_eq_comp]
  congr 1; rw [Nat.mul_add, mul_one, pow_add]; ring

private theorem qinv2_mul_q2_pow {q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    (q⁻¹ ^ 2) ^ k * (q ^ 2) ^ k = 1 := by
  rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_pow]

/-- First numerator intertwining identity before dividing by the scalar denominator. -/
theorem rMatrixNumVec_rel1 {q : ℂ} (hq : q ≠ 0) (μ₁ μ₂ x : ℂ) (a b : ℕ) :
    rMatrixNumVec q μ₁ μ₂ x (a + 1) b +
        ((q⁻¹ ^ 2) ^ a * μ₁) • rMatrixNumVec q μ₁ μ₂ x a (b + 1) =
      (μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x) • opY1 q μ₁ μ₂ (rMatrixNumVec q μ₁ μ₂ x a b) := by
  rw [rMatrixNumVec_succ_left, rMatrixNumVec_succ_right]; simp only [smul_sub, smul_smul]
  have hc := qinv2_mul_q2_pow hq a
  set v1 := opY1 q μ₁ μ₂ (rMatrixNumVec q μ₁ μ₂ x a b)
  set v2 := opY2 q μ₁ μ₂ x (rMatrixNumVec q μ₁ μ₂ x a b)
  calc _ = (-(q ^ 2) ^ b * ((q ^ 2) ^ a * x) + (q⁻¹ ^ 2) ^ a * μ₁ * (q ^ 2) ^ a * μ₂) • v1 +
        ((q ^ 2) ^ b * μ₁ - (q⁻¹ ^ 2) ^ a * μ₁ * (q ^ 2) ^ a * (q ^ 2) ^ b) • v2 := by module
    _ = (μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x) • v1 := by
      rw [show -(q ^ 2) ^ b * ((q ^ 2) ^ a * x) + (q⁻¹ ^ 2) ^ a * μ₁ * (q ^ 2) ^ a * μ₂ =
            μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x by rw [pow_add]; linear_combination (μ₁ * μ₂) * hc,
          show (q ^ 2) ^ b * μ₁ - (q⁻¹ ^ 2) ^ a * μ₁ * (q ^ 2) ^ a * (q ^ 2) ^ b = 0 by
            linear_combination -((q ^ 2) ^ b * μ₁) * hc, zero_smul, add_zero]

/-- Second numerator intertwining identity before dividing by the scalar denominator. -/
theorem rMatrixNumVec_rel2 {q : ℂ} (hq : q ≠ 0) (μ₁ μ₂ x : ℂ) (a b : ℕ) :
    ((q⁻¹ ^ 2) ^ b * μ₂) • rMatrixNumVec q μ₁ μ₂ x (a + 1) b +
        x • rMatrixNumVec q μ₁ μ₂ x a (b + 1) =
      (μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x) • opY2 q μ₁ μ₂ x (rMatrixNumVec q μ₁ μ₂ x a b) := by
  rw [rMatrixNumVec_succ_left, rMatrixNumVec_succ_right]; simp only [smul_sub, smul_smul]
  have hc := qinv2_mul_q2_pow hq b
  set v1 := opY1 q μ₁ μ₂ (rMatrixNumVec q μ₁ μ₂ x a b)
  set v2 := opY2 q μ₁ μ₂ x (rMatrixNumVec q μ₁ μ₂ x a b)
  calc _ = ((q⁻¹ ^ 2) ^ b * μ₂ * -(q ^ 2) ^ b * ((q ^ 2) ^ a * x) + x * (q ^ 2) ^ a * μ₂) • v1 +
        (-((q⁻¹ ^ 2) ^ b * μ₂ * -(q ^ 2) ^ b * μ₁) - x * (q ^ 2) ^ a * (q ^ 2) ^ b) • v2 := by
          module
    _ = (μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x) • v2 := by
      rw [show (q⁻¹ ^ 2) ^ b * μ₂ * -(q ^ 2) ^ b * ((q ^ 2) ^ a * x) + x * (q ^ 2) ^ a * μ₂ = 0 by
            linear_combination -(x * (q ^ 2) ^ a * μ₂) * hc,
          show -((q⁻¹ ^ 2) ^ b * μ₂ * -(q ^ 2) ^ b * μ₁) - x * (q ^ 2) ^ a * (q ^ 2) ^ b =
            μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x by rw [pow_add]; linear_combination (μ₁ * μ₂) * hc,
          zero_smul, zero_add]

section BinaryRMatrix
variable {q μ₁ μ₂ : ℂ}

/-- The trigonometric `R`-matrix `R_{μ₁, μ₂}(x)` on `M_{μ₁} ⊗ M_{μ₂}`. -/
noncomputable def rMatrix (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) :
    Module.End ℂ (VermaPair q μ₁ μ₂) :=
  (vermaPairBasis hq hμ₁ hμ₂).constr ℂ fun p ↦
    (rMatrixDenom q μ₁ μ₂ x (p.1 + p.2))⁻¹ • rMatrixNumVec q μ₁ μ₂ x p.1 p.2

theorem rMatrix_def (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) :
    rMatrix hq hμ₁ hμ₂ x = (vermaPairBasis hq hμ₁ hμ₂).constr ℂ fun p ↦
      (rMatrixDenom q μ₁ μ₂ x (p.1 + p.2))⁻¹ • rMatrixNumVec q μ₁ μ₂ x p.1 p.2 := by rfl

@[simp]
theorem rMatrix_tmul (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) (a b : ℕ) :
    rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      (rMatrixDenom q μ₁ μ₂ x (a + b))⁻¹ • rMatrixNumVec q μ₁ μ₂ x a b := by
  rw [← vermaPairBasis_apply hq hμ₁ hμ₂ a b, rMatrix, Module.Basis.constr_basis]

theorem rMatrix_vec_zero (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) :
    rMatrix hq hμ₁ hμ₂ x (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) = vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0 := by simp

/-- The swapped trigonometric `R`-matrix `R^{(2,1)}_{μ₂, μ₁}(z)` on `M_{μ₁} ⊗ M_{μ₂}`. -/
noncomputable def rMatrix21 (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (z : ℂ) :
    Module.End ℂ (VermaPair q μ₁ μ₂) :=
  (TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)).conj (rMatrix hq hμ₂ hμ₁ z)

theorem rMatrix21_def (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (z : ℂ) :
    rMatrix21 hq hμ₁ hμ₂ z =
      (TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)).conj
        (rMatrix hq hμ₂ hμ₁ z) := by rfl

@[simp]
theorem rMatrix21_tmul (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (z : ℂ) (a b : ℕ) :
    rMatrix21 hq hμ₁ hμ₂ z (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)
        (rMatrix hq hμ₂ hμ₁ z (vec q μ₂ b ⊗ₜ[ℂ] vec q μ₁ a)) := by
  simp [rMatrix21, LinearEquiv.conj_apply_apply]

end BinaryRMatrix

/-! #### Explicit Matrix Entries and Laurent-Polynomial Numerators -/

private def coeffY1 {R : Type*} [CommRing R] (qInv2 μ₂ : R) (f : ℕ → ℕ → R) (c d : ℕ) : R :=
  (match c with | 0 => 0 | c' + 1 => qInv2 ^ d * μ₂ * f c' d) +
    (match d with | 0 => 0 | d' + 1 => f c d')

private def coeffY2 {R : Type*} [CommRing R] (qInv2 μ₁ x : R) (f : ℕ → ℕ → R) (c d : ℕ) : R :=
  (match c with | 0 => 0 | c' + 1 => f c' d) +
    (match d with | 0 => 0 | d' + 1 => x * qInv2 ^ c * μ₁ * f c d')

private def coeffBProd {R : Type*} [CommRing R] (q2 qInv2 μ₁ μ₂ x : R) : ℕ → ℕ → ℕ → R
  | 0 => fun c d ↦ if c = 0 ∧ d = 0 then 1 else 0
  | b + 1 => fun c d ↦ μ₂ * coeffY1 qInv2 μ₂ (coeffBProd q2 qInv2 μ₁ μ₂ x b) c d -
      q2 ^ b * coeffY2 qInv2 μ₁ x (coeffBProd q2 qInv2 μ₁ μ₂ x b) c d

private def coeffABProd {R : Type*} [CommRing R] (q2 qInv2 μ₁ μ₂ x : R) : ℕ → ℕ → ℕ → ℕ → R
  | 0, b => coeffBProd q2 qInv2 μ₁ μ₂ x b
  | a + 1, b => fun c d ↦ q2 ^ a * x * coeffY1 qInv2 μ₂ (coeffABProd q2 qInv2 μ₁ μ₂ x a b) c d -
      μ₁ * coeffY2 qInv2 μ₁ x (coeffABProd q2 qInv2 μ₁ μ₂ x a b) c d

/-- Ring-polymorphic numerator coefficient of the trigonometric `R`-matrix. -/
def rMatrixNumCoeff {R : Type*} [CommRing R] (q2 qInv2 μ₁ μ₂ x : R) (a b c d : ℕ) : R :=
  (-1 : R) ^ a * q2 ^ (a * b) * coeffABProd q2 qInv2 μ₁ μ₂ x a b c d

theorem map_rMatrixNumCoeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q2 qInv2 μ₁ μ₂ x : R) (a b c d : ℕ) :
    φ (rMatrixNumCoeff q2 qInv2 μ₁ μ₂ x a b c d) =
      rMatrixNumCoeff (φ q2) (φ qInv2) (φ μ₁) (φ μ₂) (φ x) a b c d := by
  have hY1 : ∀ (f : ℕ → ℕ → R) c d, φ (coeffY1 qInv2 μ₂ f c d) =
      coeffY1 (φ qInv2) (φ μ₂) (fun i j ↦ φ (f i j)) c d := fun _ c d ↦ by
    cases c <;> cases d <;> simp [coeffY1]
  have hY2 : ∀ (f : ℕ → ℕ → R) c d, φ (coeffY2 qInv2 μ₁ x f c d) =
      coeffY2 (φ qInv2) (φ μ₁) (φ x) (fun i j ↦ φ (f i j)) c d := fun _ c d ↦ by
    cases c <;> cases d <;> simp [coeffY2]
  have hB : ∀ b c d, φ (coeffBProd q2 qInv2 μ₁ μ₂ x b c d) =
      coeffBProd (φ q2) (φ qInv2) (φ μ₁) (φ μ₂) (φ x) b c d := fun b ↦ by
    induction b with
    | zero => intro c d; simp only [coeffBProd]; split_ifs <;> simp
    | succ b ih =>
      intro c d; simp only [coeffBProd, map_sub, map_mul, map_pow, hY1, hY2]
      rw [show (fun i j ↦ φ (coeffBProd q2 qInv2 μ₁ μ₂ x b i j)) = _ from
        funext fun i ↦ funext (ih i)]
  have hAB : ∀ a b c d, φ (coeffABProd q2 qInv2 μ₁ μ₂ x a b c d) =
      coeffABProd (φ q2) (φ qInv2) (φ μ₁) (φ μ₂) (φ x) a b c d := fun a ↦ by
    induction a with
    | zero => exact hB
    | succ a ih =>
      intro b c d; simp only [coeffABProd, map_sub, map_mul, map_pow, hY1, hY2]
      rw [show (fun i j ↦ φ (coeffABProd q2 qInv2 μ₁ μ₂ x a b i j)) = _ from
        funext fun i ↦ funext (ih b i)]
  simp [rMatrixNumCoeff, hAB]

private theorem coeffABProd_eq_zero_of_ne {R : Type*} [CommRing R] (q2 qInv2 μ₁ μ₂ x : R)
    (a b c d : ℕ) (h : c + d ≠ a + b) : coeffABProd q2 qInv2 μ₁ μ₂ x a b c d = 0 := by
  have hY1 : ∀ {r} {f : ℕ → ℕ → R}, (∀ i j, i + j ≠ r → f i j = 0) →
      ∀ {c d}, c + d ≠ r + 1 → coeffY1 qInv2 μ₂ f c d = 0 := fun {_ _} hf {c d} hcd ↦ by
    rcases c with _ | c <;> rcases d with _ | d <;> simp only [coeffY1, zero_add, add_zero]
    · exact hf 0 d (by omega)
    · rw [hf c 0 (by omega), mul_zero]
    · rw [hf c (d + 1) (by omega), hf (c + 1) d (by omega), mul_zero, add_zero]
  have hY2 : ∀ {r} {f : ℕ → ℕ → R}, (∀ i j, i + j ≠ r → f i j = 0) →
      ∀ {c d}, c + d ≠ r + 1 → coeffY2 qInv2 μ₁ x f c d = 0 := fun {_ _} hf {c d} hcd ↦ by
    rcases c with _ | c <;> rcases d with _ | d <;> simp only [coeffY2, zero_add, add_zero]
    · rw [hf 0 d (by omega), mul_zero]
    · exact hf c 0 (by omega)
    · rw [hf c (d + 1) (by omega), hf (c + 1) d (by omega), mul_zero, add_zero]
  have hB : ∀ b c d, c + d ≠ b → coeffBProd q2 qInv2 μ₁ μ₂ x b c d = 0 := fun b ↦ by
    induction b with
    | zero => intro c d hcd; exact ite_eq_right_iff.mpr fun ⟨hc, hd⟩ ↦ absurd (by omega) hcd
    | succ b ih => intro c d hcd; simp [coeffBProd, hY1 ih hcd, hY2 ih hcd]
  induction a generalizing b c d with
  | zero => exact hB b c d (by simpa using h)
  | succ a ih =>
    have hcd : c + d ≠ (a + b) + 1 := by omega
    simp [coeffABProd, hY1 (ih b) hcd, hY2 (ih b) hcd]

/-- Complex numerator matrix entry of `R(x)(v_a ⊗ w_b)` at `v_c ⊗ w_d`. -/
noncomputable def rMatrixNumEntry (q μ₁ μ₂ x : ℂ) (a b c d : ℕ) : ℂ :=
  rMatrixNumCoeff (q ^ 2) (q⁻¹ ^ 2) μ₁ μ₂ x a b c d

theorem rMatrixNumEntry_def (q μ₁ μ₂ x : ℂ) (a b c d : ℕ) :
    rMatrixNumEntry q μ₁ μ₂ x a b c d =
      rMatrixNumCoeff (q ^ 2) (q⁻¹ ^ 2) μ₁ μ₂ x a b c d := by rfl
theorem rMatrixNumEntry_eq_zero_of_ne (q μ₁ μ₂ x : ℂ) {a b c d : ℕ} (h : c + d ≠ a + b) :
    rMatrixNumEntry q μ₁ μ₂ x a b c d = 0 := by
  simp [rMatrixNumEntry, rMatrixNumCoeff, coeffABProd_eq_zero_of_ne _ _ _ _ _ a b c d h]
/-- Explicit complex matrix entry of `R_{μ₁, μ₂}(x)` from `(a, b)` to `(c, d)`. -/
noncomputable def rMatrixEntry (q μ₁ μ₂ x : ℂ) (a b c d : ℕ) : ℂ :=
  rMatrixNumEntry q μ₁ μ₂ x a b c d / rMatrixDenom q μ₁ μ₂ x (a + b)
theorem rMatrixEntry_def (q μ₁ μ₂ x : ℂ) (a b c d : ℕ) :
    rMatrixEntry q μ₁ μ₂ x a b c d =
      rMatrixNumEntry q μ₁ μ₂ x a b c d / rMatrixDenom q μ₁ μ₂ x (a + b) := by rfl

theorem rMatrixEntry_eq_zero_of_ne (q μ₁ μ₂ x : ℂ) {a b c d : ℕ} (h : c + d ≠ a + b) :
    rMatrixEntry q μ₁ μ₂ x a b c d = 0 := by
  rw [rMatrixEntry, rMatrixNumEntry_eq_zero_of_ne q μ₁ μ₂ x h, zero_div]

section BinaryRMatrixProps
variable {q μ₁ μ₂ : ℂ}

private theorem repr_tmul_pair (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (i j c d : ℕ) :
    (vermaPairBasis hq hμ₁ hμ₂).repr (vec q μ₁ i ⊗ₜ[ℂ] vec q μ₂ j) (c, d) =
      if i = c ∧ j = d then 1 else 0 := by
  rw [← vermaPairBasis_apply hq hμ₁ hμ₂ i j, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Prod.mk.injEq]

private theorem repr_opY1 (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (v : VermaPair q μ₁ μ₂) (c d : ℕ) :
    (vermaPairBasis hq hμ₁ hμ₂).repr (opY1 q μ₁ μ₂ v) (c, d) =
      coeffY1 (q⁻¹ ^ 2) μ₂ (fun i j ↦ (vermaPairBasis hq hμ₁ hμ₂).repr v (i, j)) c d := by
  let b := vermaPairBasis hq hμ₁ hμ₂
  let L : VermaPair q μ₁ μ₂ →ₗ[ℂ] ℂ :=
    (match c with | 0 => 0 | c' + 1 => ((q⁻¹ ^ 2) ^ d * μ₂) • b.coord (c', d)) +
      (match d with | 0 => 0 | d' + 1 => b.coord (c, d'))
  have hv := LinearMap.congr_fun (b.ext fun ⟨i, j⟩ ↦ by
    simp only [b, L, LinearMap.comp_apply, LinearMap.add_apply, vermaPairBasis_apply, opY1_tmul,
      map_add, map_smul, Module.Basis.coord_apply]
    rcases c with _ | c' <;> rcases d with _ | d' <;>
      simp only [LinearMap.zero_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        repr_tmul_pair hq hμ₁ hμ₂, Nat.succ.injEq, smul_eq_mul] <;> split_ifs <;> simp_all :
    b.coord (c, d) ∘ₗ opY1 q μ₁ μ₂ = L) v
  rcases c with _ | c' <;> rcases d with _ | d' <;> simpa [L, b, coeffY1] using hv

private theorem repr_opY2 (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ)
    (v : VermaPair q μ₁ μ₂) (c d : ℕ) :
    (vermaPairBasis hq hμ₁ hμ₂).repr (opY2 q μ₁ μ₂ x v) (c, d) =
      coeffY2 (q⁻¹ ^ 2) μ₁ x (fun i j ↦ (vermaPairBasis hq hμ₁ hμ₂).repr v (i, j)) c d := by
  let b := vermaPairBasis hq hμ₁ hμ₂
  let L : VermaPair q μ₁ μ₂ →ₗ[ℂ] ℂ :=
    (match c with | 0 => 0 | c' + 1 => b.coord (c', d)) +
      (match d with | 0 => 0 | d' + 1 => (x * (q⁻¹ ^ 2) ^ c * μ₁) • b.coord (c, d'))
  have hv := LinearMap.congr_fun (b.ext fun ⟨i, j⟩ ↦ by
    simp only [b, L, LinearMap.comp_apply, LinearMap.add_apply, vermaPairBasis_apply, opY2_tmul,
      map_add, map_smul, Module.Basis.coord_apply]
    rcases c with _ | c' <;> rcases d with _ | d' <;>
      simp only [LinearMap.zero_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        repr_tmul_pair hq hμ₁ hμ₂, Nat.succ.injEq, smul_eq_mul] <;>
      split_ifs <;> simp_all [mul_assoc] :
    b.coord (c, d) ∘ₗ opY2 q μ₁ μ₂ x = L) v
  rcases c with _ | c' <;> rcases d with _ | d' <;> simpa [L, b, coeffY2] using hv

/-- The basis coordinate of `rMatrix` matches `rMatrixEntry`. -/
theorem vermaPairBasis_repr_rMatrix (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ)
    (a b c d : ℕ) :
    (vermaPairBasis hq hμ₁ hμ₂).repr (rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) (c, d) =
      rMatrixEntry q μ₁ μ₂ x a b c d := by
  have hB : ∀ b c d, (vermaPairBasis hq hμ₁ hμ₂).repr
        (rFactorBProd q μ₁ μ₂ x b (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0)) (c, d) =
      coeffBProd (q ^ 2) (q⁻¹ ^ 2) μ₁ μ₂ x b c d := fun b ↦ by
    induction b with
    | zero =>
      intro c d; rw [rFactorBProd, one_apply_eq_self, repr_tmul_pair hq hμ₁ hμ₂, coeffBProd]
      simp [eq_comm]
    | succ b ih =>
      intro c d; simp only [rFactorBProd, mul_apply_eq_comp, rFactorB, LinearMap.sub_apply,
        LinearMap.smul_apply, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        smul_eq_mul, repr_opY1, repr_opY2, coeffBProd]
      rw [show (fun i j ↦ (vermaPairBasis hq hμ₁ hμ₂).repr _ (i, j)) = _ from
        funext fun i ↦ funext (ih i)]
  have hAB : ∀ a b c d, (vermaPairBasis hq hμ₁ hμ₂).repr
        ((rFactorAProd q μ₁ μ₂ x a * rFactorBProd q μ₁ μ₂ x b) (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0))
        (c, d) = coeffABProd (q ^ 2) (q⁻¹ ^ 2) μ₁ μ₂ x a b c d := fun a ↦ by
    induction a with
    | zero => intro b c d; simpa [rFactorAProd, coeffABProd] using hB b c d
    | succ a ih =>
      intro b c d
      rw [show (rFactorAProd q μ₁ μ₂ x (a + 1) * rFactorBProd q μ₁ μ₂ x b)
          (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) = rFactorA q μ₁ μ₂ x a
          ((rFactorAProd q μ₁ μ₂ x a * rFactorBProd q μ₁ μ₂ x b)
            (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0)) by simp [rFactorAProd, mul_assoc]]
      simp only [rFactorA, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, repr_opY1, repr_opY2, coeffABProd]
      rw [show (fun i j ↦ (vermaPairBasis hq hμ₁ hμ₂).repr _ (i, j)) = _ from
        funext fun i ↦ funext (ih b i)]
  rw [rMatrix_tmul, rMatrixNumVec, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    hAB, smul_eq_mul, smul_eq_mul, rMatrixEntry, rMatrixNumEntry, rMatrixNumCoeff, div_eq_inv_mul]

/-- Expansion of `rMatrix` on a pure tensor in terms of `rMatrixEntry`. -/
theorem rMatrix_tmul_eq_sum (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) (a b : ℕ) :
    rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      ∑ c ∈ Finset.range (a + b + 1),
        rMatrixEntry q μ₁ μ₂ x a b c (a + b - c) • (vec q μ₁ c ⊗ₜ[ℂ] vec q μ₂ (a + b - c)) := by
  let B := vermaPairBasis hq hμ₁ hμ₂
  let v := rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)
  have hsub : (B.repr v).support ⊆ (Finset.range (a + b + 1)).image (fun c ↦ (c, a + b - c)) := by
    intro ⟨c, d⟩ hmem
    have hne : rMatrixEntry q μ₁ μ₂ x a b c d ≠ 0 := by
      rw [← vermaPairBasis_repr_rMatrix hq hμ₁ hμ₂ x a b c d]; exact Finsupp.mem_support_iff.mp hmem
    have hcd : c + d = a + b := by
      by_contra h; exact hne (rMatrixEntry_eq_zero_of_ne q μ₁ μ₂ x h)
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
  calc v = Finsupp.linearCombination ℂ B (B.repr v) := (B.linearCombination_repr v).symm
    _ = ∑ p ∈ (Finset.range (a + b + 1)).image (fun c ↦ (c, a + b - c)), B.repr v p • B p := by
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ zero_smul _ _)
    _ = ∑ c ∈ Finset.range (a + b + 1),
          rMatrixEntry q μ₁ μ₂ x a b c (a + b - c) • (vec q μ₁ c ⊗ₜ[ℂ] vec q μ₂ (a + b - c)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [vermaPairBasis_apply, vermaPairBasis_repr_rMatrix]

/-- The trigonometric `R`-matrix preserves each binary weight subspace. -/
theorem rMatrix_mem_weightSubspace (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) (r : ℕ)
    {v : VermaPair q μ₁ μ₂} (hv : v ∈ vermaPairWeightSubspace q μ₁ μ₂ r) :
    rMatrix hq hμ₁ hμ₂ x v ∈ vermaPairWeightSubspace q μ₁ μ₂ r := by
  rw [vermaPairWeightSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
  rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩; dsimp only at hab ⊢; rw [rMatrix_tmul_eq_sum]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ ?_
  have hcle : c ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  exact tmul_mem_vermaPairWeightSubspace (by omega)

/-! #### Intertwining Relations, Uniqueness, Unitarity, and Weight-One Formulas -/

/-- First defining intertwining relation of `rMatrix`: `R(x) ∘ X_1 = Y_1 ∘ R(x)`. -/
theorem rMatrix_opX1 (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) (a b : ℕ)
    (hd : rMatrixDenom q μ₁ μ₂ x (a + b + 1) ≠ 0) :
    rMatrix hq hμ₁ hμ₂ x (opX1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
      opY1 q μ₁ μ₂ (rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) := by
  have hd_succ := rMatrixDenom_succ q μ₁ μ₂ x (a + b)
  have hfac : μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x ≠ 0 := by
    rw [hd_succ] at hd; exact right_ne_zero_of_mul hd
  simp only [opX1_tmul, map_add, map_smul, rMatrix_tmul]
  rw [show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega,
    smul_comm ((q⁻¹ ^ 2) ^ a * μ₁), ← smul_add, rMatrixNumVec_rel1 hq, smul_smul, hd_succ,
    mul_inv, mul_assoc, inv_mul_cancel₀ hfac, mul_one]

/-- Second defining intertwining relation of `rMatrix`: `R(x) ∘ X_2(x) = Y_2(x) ∘ R(x)`. -/
theorem rMatrix_opX2 (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) (a b : ℕ)
    (hd : rMatrixDenom q μ₁ μ₂ x (a + b + 1) ≠ 0) :
    rMatrix hq hμ₁ hμ₂ x (opX2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
      opY2 q μ₁ μ₂ x (rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) := by
  have hd_succ := rMatrixDenom_succ q μ₁ μ₂ x (a + b)
  have hfac : μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x ≠ 0 := by
    rw [hd_succ] at hd; exact right_ne_zero_of_mul hd
  simp only [opX2_tmul, map_add, map_smul, rMatrix_tmul]
  rw [show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega,
    smul_comm ((q⁻¹ ^ 2) ^ b * μ₂), smul_comm x, ← smul_add, rMatrixNumVec_rel2 hq, smul_smul,
    hd_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hfac, mul_one]

theorem rMatrix_opX1_of_mem_weightSubspace (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ)
    {d r : ℕ} (hdr : d < r) (hd : rMatrixDenom q μ₁ μ₂ x r ≠ 0)
    {v : VermaPair q μ₁ μ₂} (hv : v ∈ vermaPairWeightSubspace q μ₁ μ₂ d) :
    rMatrix hq hμ₁ hμ₂ x (opX1 q μ₁ μ₂ v) = opY1 q μ₁ μ₂ (rMatrix hq hμ₁ hμ₂ x v) := by
  rw [vermaPairWeightSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hv
  rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
  exact rMatrix_opX1 hq hμ₁ hμ₂ x a b (rMatrixDenom_ne_zero_of_le (r₁ := a + b + 1) (by omega) hd)

theorem rMatrix_opX2_of_mem_weightSubspace (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ)
    {d r : ℕ} (hdr : d < r) (hd : rMatrixDenom q μ₁ μ₂ x r ≠ 0)
    {v : VermaPair q μ₁ μ₂} (hv : v ∈ vermaPairWeightSubspace q μ₁ μ₂ d) :
    rMatrix hq hμ₁ hμ₂ x (opX2 q μ₁ μ₂ x v) = opY2 q μ₁ μ₂ x (rMatrix hq hμ₁ hμ₂ x v) := by
  rw [vermaPairWeightSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hv
  rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
  exact rMatrix_opX2 hq hμ₁ hμ₂ x a b (rMatrixDenom_ne_zero_of_le (r₁ := a + b + 1) (by omega) hd)

private theorem vermaPair_eq_zero_of_recurrence (r : ℕ) (D : Module.End ℂ (VermaPair q μ₁ μ₂))
    (h0 : D (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) = 0) (α β γ δ : ℕ → ℕ → ℂ)
    (hdet : ∀ a b, a + b < r → α a b * δ a b - β a b * γ a b ≠ 0)
    (h1 : ∀ a b, a + b < r → D (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = 0 →
      α a b • D (vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b) +
        β a b • D (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) = 0)
    (h2 : ∀ a b, a + b < r → D (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = 0 →
      γ a b • D (vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b) +
        δ a b • D (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) = 0) :
    ∀ a b, a + b ≤ r → D (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = 0 := by
  have hD : ∀ d ≤ r, ∀ a b, a + b = d → D (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = 0 := fun d ↦ by
    induction d with
    | zero => intro _ a b hab; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; exact h0
    | succ d ih =>
      intro hd_le a b hab
      have hstep : ∀ a' b', a' + b' = d → D (vec q μ₁ (a' + 1) ⊗ₜ[ℂ] vec q μ₂ b') = 0 ∧
          D (vec q μ₁ a' ⊗ₜ[ℂ] vec q μ₂ (b' + 1)) = 0 := fun a' b' hab' ↦ by
        have hlt : a' + b' < r := by omega
        have hp := ih (by omega) a' b' hab'; have e1 := h1 a' b' hlt hp; have e2 := h2 a' b' hlt hp
        set u := D (vec q μ₁ (a' + 1) ⊗ₜ[ℂ] vec q μ₂ b')
        set w := D (vec q μ₁ a' ⊗ₜ[ℂ] vec q μ₂ (b' + 1))
        have hu : (α a' b' * δ a' b' - β a' b' * γ a' b') • u = 0 := by
          rw [← show δ a' b' • (α a' b' • u + β a' b' • w) -
              β a' b' • (γ a' b' • u + δ a' b' • w) = 0 by rw [e1, e2]; simp]
          simp only [smul_add, smul_smul]; module
        have hw : (α a' b' * δ a' b' - β a' b' * γ a' b') • w = 0 := by
          rw [← show α a' b' • (γ a' b' • u + δ a' b' • w) -
              γ a' b' • (α a' b' • u + β a' b' • w) = 0 by rw [e1, e2]; simp]
          simp only [smul_add, smul_smul]; module
        exact ⟨(smul_eq_zero.mp hu).resolve_left (hdet a' b' hlt),
          (smul_eq_zero.mp hw).resolve_left (hdet a' b' hlt)⟩
      rcases a with _ | a'
      · rcases b with _ | b'
        · omega
        · exact (hstep 0 b' (by omega)).2
      · exact (hstep a' b (by omega)).1
  exact fun a b hab ↦ hD (a + b) hab a b rfl

/-- Uniqueness of the trigonometric `R`-matrix on all weight subspaces of degree `≤ r`. -/
theorem rMatrix_unique {x : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (r : ℕ)
    (hd : rMatrixDenom q μ₁ μ₂ x r ≠ 0) (R : Module.End ℂ (VermaPair q μ₁ μ₂))
    (h0 : R (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) = vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0)
    (h1 : ∀ a b, a + b < r →
      R (opX1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        opY1 q μ₁ μ₂ (R (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)))
    (h2 : ∀ a b, a + b < r →
      R (opX2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        opY2 q μ₁ μ₂ x (R (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b))) :
    ∀ a b, a + b ≤ r →
      R (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) := by
  intro a b hab
  refine sub_eq_zero.mp (vermaPair_eq_zero_of_recurrence r (R - rMatrix hq hμ₁ hμ₂ x) (by simp [h0])
    (fun _ _ ↦ 1) (fun a _ ↦ (q⁻¹ ^ 2) ^ a * μ₁) (fun _ b ↦ (q⁻¹ ^ 2) ^ b * μ₂) (fun _ _ ↦ x)
    (fun a b hlt ↦ ?_) (fun a b hlt hp ↦ ?_) (fun a b hlt hp ↦ ?_) a b hab)
  · have hfac := (rMatrixDenom_ne_zero_iff q μ₁ μ₂ x r).mp hd (a + b) hlt
    rw [show 1 * x - (q⁻¹ ^ 2) ^ a * μ₁ * ((q⁻¹ ^ 2) ^ b * μ₂) =
        -(q⁻¹ ^ 2) ^ (a + b) * (μ₁ * μ₂ - (q ^ 2) ^ (a + b) * x) by
      have hc := qinv2_mul_q2_pow hq (a + b); rw [pow_add]; linear_combination -x * hc]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hfac
  · have hd' := rMatrixDenom_ne_zero_of_le (r₁ := a + b + 1) (by omega) hd
    simpa [opX1_tmul, map_add, map_smul] using
      (by rw [LinearMap.sub_apply, h1 a b hlt, rMatrix_opX1 hq hμ₁ hμ₂ x a b hd', ← map_sub,
        show R _ - rMatrix hq hμ₁ hμ₂ x _ = 0 from hp, map_zero] :
      (R - rMatrix hq hμ₁ hμ₂ x) (opX1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) = 0)
  · have hd' := rMatrixDenom_ne_zero_of_le (r₁ := a + b + 1) (by omega) hd
    simpa [opX2_tmul, map_add, map_smul] using
      (by rw [LinearMap.sub_apply, h2 a b hlt, rMatrix_opX2 hq hμ₁ hμ₂ x a b hd', ← map_sub,
        show R _ - rMatrix hq hμ₁ hμ₂ x _ = 0 from hp, map_zero] :
      (R - rMatrix hq hμ₁ hμ₂ x) (opX2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) = 0)

private theorem comm_conj_ops {x : ℂ} (hx : x ≠ 0) (q μ₁ μ₂ : ℂ) :
    let e := TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)
    e.conj (opX1 q μ₂ μ₁) = opY1 q μ₁ μ₂ ∧ e.conj (opY1 q μ₂ μ₁) = opX1 q μ₁ μ₂ ∧
      x • e.conj (opX2 q μ₂ μ₁ x⁻¹) = opY2 q μ₁ μ₂ x ∧
      x • e.conj (opY2 q μ₂ μ₁ x⁻¹) = opX2 q μ₁ μ₂ x := by
  refine ⟨vermaPair_linearMap_ext fun a b ↦ by simp [LinearEquiv.conj_apply_apply, add_comm],
    vermaPair_linearMap_ext fun a b ↦ by simp [LinearEquiv.conj_apply_apply, add_comm],
    vermaPair_linearMap_ext fun a b ↦ ?_, vermaPair_linearMap_ext fun a b ↦ ?_⟩
  · simp only [LinearMap.smul_apply, LinearEquiv.conj_apply_apply, TensorProduct.comm_symm_tmul,
      opX2_tmul, map_add, map_smul, TensorProduct.comm_tmul, smul_add, smul_smul,
      mul_inv_cancel₀ hx, one_smul, opY2_tmul]; rw [add_comm]
  · simp only [LinearMap.smul_apply, LinearEquiv.conj_apply_apply, TensorProduct.comm_symm_tmul,
      opY2_tmul, map_add, map_smul, TensorProduct.comm_tmul, smul_add, smul_smul, opX2_tmul]
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul, add_comm]

/-- Unitarity of the binary trigonometric `R`-matrix: `R^{(1,2)}(x) ∘ R^{(2,1)}(x⁻¹) = id` on
all weight subspaces of degree `≤ r`. -/
theorem rMatrix_comp_rMatrix21 {x : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hx : x ≠ 0)
    (r : ℕ) (hd1 : rMatrixDenom q μ₁ μ₂ x r ≠ 0) (hd2 : rMatrixDenom q μ₂ μ₁ x⁻¹ r ≠ 0) :
    ∀ a b, a + b ≤ r →
      rMatrix hq hμ₁ hμ₂ x (rMatrix21 hq hμ₁ hμ₂ x⁻¹ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b := by
  set T : Module.End ℂ (VermaPair q μ₁ μ₂) := rMatrix hq hμ₁ hμ₂ x ∘ₗ rMatrix21 hq hμ₁ hμ₂ x⁻¹
  set D : Module.End ℂ (VermaPair q μ₁ μ₂) := T - LinearMap.id
  obtain ⟨hcx1, hcy1, hcx2, hcy2⟩ := comm_conj_ops hx q μ₁ μ₂
  have hT_mem : ∀ a b, rMatrix21 hq hμ₁ hμ₂ x⁻¹ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) ∈
      vermaPairWeightSubspace q μ₁ μ₂ (a + b) := fun a b ↦ by
    rw [rMatrix21_tmul, rMatrix_tmul_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun c hc ↦ by
      rw [map_smul, TensorProduct.comm_tmul]; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      exact Submodule.smul_mem _ _ (tmul_mem_vermaPairWeightSubspace (by omega))
  intro a b hab
  refine sub_eq_zero.mp (vermaPair_eq_zero_of_recurrence r D (by simp [D, T])
    (fun _ b ↦ (q⁻¹ ^ 2) ^ b * μ₂) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun a _ ↦ x * ((q⁻¹ ^ 2) ^ a * μ₁))
    (fun a b hlt ↦ ?_) (fun a b hlt hp ↦ ?_) (fun a b hlt hp ↦ ?_) a b hab)
  · have hfac := (rMatrixDenom_ne_zero_iff q μ₂ μ₁ x⁻¹ r).mp hd2 (a + b) hlt
    rw [show (q⁻¹ ^ 2) ^ b * μ₂ * (x * ((q⁻¹ ^ 2) ^ a * μ₁)) - 1 * 1 =
        x * (q⁻¹ ^ 2) ^ (a + b) * (μ₂ * μ₁ - (q ^ 2) ^ (a + b) * x⁻¹) by
      have hc := qinv2_mul_q2_pow hq (a + b); have hxx := mul_inv_cancel₀ hx
      rw [pow_add]; linear_combination hc +
        ((q⁻¹ ^ 2) ^ a * (q⁻¹ ^ 2) ^ b * (q ^ 2) ^ a * (q ^ 2) ^ b) * hxx]
    exact mul_ne_zero (mul_ne_zero hx (by positivity)) hfac
  · have hd2' := rMatrixDenom_ne_zero_of_le (r₁ := b + a + 1) (by omega) hd2
    have h21 : rMatrix21 hq hμ₁ hμ₂ x⁻¹ (opY1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        opX1 q μ₁ μ₂ (rMatrix21 hq hμ₁ hμ₂ x⁻¹ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) := by
      rw [← hcx1, ← hcy1]
      simp only [rMatrix21, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
        TensorProduct.comm_symm_tmul, rMatrix_opX1 hq hμ₂ hμ₁ x⁻¹ b a hd2']
    have hcomm : T (opY1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        opY1 q μ₁ μ₂ (T (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) := by
      simpa only [T, LinearMap.comp_apply, h21] using
        rMatrix_opX1_of_mem_weightSubspace hq hμ₁ hμ₂ x hlt hd1 (hT_mem a b)
    simpa [opY1_tmul, map_add, map_smul] using (by
      rw [show D _ = T _ - _ from rfl, LinearMap.id_apply, hcomm, ← map_sub,
        show T (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) - vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b = 0 by
          simpa [D] using hp, map_zero] : D (opY1 q μ₁ μ₂ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) = 0)
  · have hd2' := rMatrixDenom_ne_zero_of_le (r₁ := b + a + 1) (by omega) hd2
    have h21 : rMatrix21 hq hμ₁ hμ₂ x⁻¹ (opY2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        opX2 q μ₁ μ₂ x (rMatrix21 hq hμ₁ hμ₂ x⁻¹ (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) := by
      rw [← hcx2, ← hcy2]
      simp only [rMatrix21, LinearMap.smul_apply, map_smul, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_apply_apply, TensorProduct.comm_symm_tmul,
        rMatrix_opX2 hq hμ₂ hμ₁ x⁻¹ b a hd2']
    have hcomm : T (opY2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        opY2 q μ₁ μ₂ x (T (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) := by
      simpa only [T, LinearMap.comp_apply, h21] using
        rMatrix_opX2_of_mem_weightSubspace hq hμ₁ hμ₂ x hlt hd1 (hT_mem a b)
    simpa [opY2_tmul, map_add, map_smul] using (by
      rw [show D _ = T _ - _ from rfl, LinearMap.id_apply, hcomm, ← map_sub,
        show T (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) - vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b = 0 by
          simpa [D] using hp, map_zero] : D (opY2 q μ₁ μ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) = 0)

/-- Reverse unitarity: `R^{(2,1)}(x⁻¹) ∘ R^{(1,2)}(x) = id` on weight subspaces of degree `≤ r`. -/
theorem rMatrix21_comp_rMatrix {x : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hx : x ≠ 0)
    (r : ℕ) (hd1 : rMatrixDenom q μ₁ μ₂ x r ≠ 0) (hd2 : rMatrixDenom q μ₂ μ₁ x⁻¹ r ≠ 0) :
    ∀ a b, a + b ≤ r →
      rMatrix21 hq hμ₁ hμ₂ x⁻¹ (rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) =
        vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b := fun a b hab ↦ by
  have hsw := rMatrix_comp_rMatrix21 hq hμ₂ hμ₁ (inv_ne_zero hx) r hd2 (by simpa using hd1) b a
    (by omega)
  rw [show rMatrix21 hq hμ₂ hμ₁ x⁻¹⁻¹ (vec q μ₂ b ⊗ₜ[ℂ] vec q μ₁ a) =
      TensorProduct.comm ℂ (VermaModule q μ₁) (VermaModule q μ₂)
        (rMatrix hq hμ₁ hμ₂ x (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b)) by
      simp [rMatrix21, LinearEquiv.conj_apply_apply]] at hsw
  simpa [rMatrix21, LinearEquiv.conj_apply_apply] using
    congrArg (TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)) hsw

/-- Explicit weight-one formula for `R(x)(f v_{μ₁} ⊗ v_{μ₂})`. -/
theorem rMatrix_one_zero (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) :
    rMatrix hq hμ₁ hμ₂ x (vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0) =
      ((μ₁ - x * μ₂) / (μ₁ * μ₂ - x)) • (vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0) +
        (x * (μ₁ ^ 2 - 1) / (μ₁ * μ₂ - x)) • (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1) := by
  rw [rMatrix_tmul, rMatrixNumVec_succ_left, rMatrixNumVec_zero_zero]
  simp only [Nat.add_zero, opY1_tmul, opY2_tmul, rMatrixDenom, Finset.prod_range_one, pow_zero,
    one_mul, smul_sub, smul_add, smul_smul, div_eq_inv_mul]; module

/-- Explicit weight-one formula for `R(x)(v_{μ₁} ⊗ f v_{μ₂})`. -/
theorem rMatrix_zero_one (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (x : ℂ) :
    rMatrix hq hμ₁ hμ₂ x (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1) =
      ((μ₂ ^ 2 - 1) / (μ₁ * μ₂ - x)) • (vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0) +
        ((μ₂ - μ₁ * x) / (μ₁ * μ₂ - x)) • (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1) := by
  rw [rMatrix_tmul, rMatrixNumVec_succ_right, rMatrixNumVec_zero_zero]
  simp only [Nat.zero_add, opY1_tmul, opY2_tmul, rMatrixDenom, Finset.prod_range_one, pow_zero,
    one_mul, one_smul, smul_sub, smul_add, smul_smul, div_eq_inv_mul]; module

/-- Explicit weight-one formula for `R^{(2,1)}(z)(f v_{μ₁} ⊗ v_{μ₂})`. -/
theorem rMatrix21_one_zero (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (z : ℂ) :
    rMatrix21 hq hμ₁ hμ₂ z (vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0) =
      ((μ₁ - z * μ₂) / (μ₁ * μ₂ - z)) • (vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0) +
        ((μ₁ ^ 2 - 1) / (μ₁ * μ₂ - z)) • (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1) := by
  rw [rMatrix21_tmul, rMatrix_zero_one, map_add, map_smul, map_smul,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]; congr 1 <;> (congr 1; ring)

/-- Explicit weight-one formula for `R^{(2,1)}(z)(v_{μ₁} ⊗ f v_{μ₂})`. -/
theorem rMatrix21_zero_one (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (z : ℂ) :
    rMatrix21 hq hμ₁ hμ₂ z (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1) =
      (z * (μ₂ ^ 2 - 1) / (μ₁ * μ₂ - z)) • (vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0) +
        ((μ₂ - μ₁ * z) / (μ₁ * μ₂ - z)) • (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1) := by
  rw [rMatrix21_tmul, rMatrix_one_zero, map_add, map_smul, map_smul,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]; congr 1 <;> (congr 1; ring)

end BinaryRMatrixProps

/-! #### Integer-Coefficient Laurent Polynomial Representation -/

/-- Additive evaluation of four-variable integer Laurent polynomials at `v : Fin 4 → ℂ`. -/
noncomputable def laurentEval4 (v : Fin 4 → ℂ) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) →+ ℂ :=
  AddMonoidAlgebra.liftNC (Int.castAddHom ℂ) fun (e : Multiplicative (Fin 4 → ℤ)) ↦
    ∏ i : Fin 4, v i ^ (Multiplicative.toAdd e i)

theorem laurentEval4_def (v : Fin 4 → ℂ) :
    laurentEval4 v = AddMonoidAlgebra.liftNC (Int.castAddHom ℂ)
      fun (e : Multiplicative (Fin 4 → ℤ)) ↦ ∏ i : Fin 4, v i ^ (Multiplicative.toAdd e i) := by rfl

@[simp]
theorem laurentEval4_single (v : Fin 4 → ℂ) (e : Fin 4 → ℤ) (c : ℤ) :
    laurentEval4 v (AddMonoidAlgebra.single e c) = (c : ℂ) * ∏ i : Fin 4, v i ^ e i := by
  simp [laurentEval4]

private noncomputable def lMon (i : Fin 4) (k : ℤ) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  AddMonoidAlgebra.single (Pi.single i k) (1 : ℤ)

/-- Integer-coefficient Laurent polynomial in `(x, q, μ₁, μ₂)` for the numerator of `R(x)`. -/
noncomputable def rMatrixNumLaurent (a b c d : ℕ) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  rMatrixNumCoeff (lMon 1 2) (lMon 1 (-2)) (lMon 2 1) (lMon 3 1) (lMon 0 1) a b c d

theorem rMatrixNumLaurent_def (a b c d : ℕ) : rMatrixNumLaurent a b c d =
    rMatrixNumCoeff (AddMonoidAlgebra.single (Pi.single 1 (2 : ℤ)) 1)
      (AddMonoidAlgebra.single (Pi.single 1 (-2 : ℤ)) 1)
      (AddMonoidAlgebra.single (Pi.single 2 (1 : ℤ)) 1)
      (AddMonoidAlgebra.single (Pi.single 3 (1 : ℤ)) 1)
      (AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) 1) a b c d := by rfl

section RMatrixLaurentPoly

private abbrev MonPred (p : (Fin 4 → ℤ) → Prop) (P : AddMonoidAlgebra ℤ (Fin 4 → ℤ)) : Prop :=
  ∀ e ∈ P.coeff.support, p e

private theorem monPred_one {p} (h0 : p 0) : MonPred p 1 := fun _ he ↦ by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at he
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset he)) ▸ h0
private theorem monPred_lMon {p} (j : Fin 4) (k : ℤ) (hp : p (Pi.single j k)) :
    MonPred p (lMon j k) := fun _ he ↦ by
  rw [lMon, AddMonoidAlgebra.coeff_single] at he
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset he)) ▸ hp
private theorem monPred_add {p} {P Q} (hP : MonPred p P) (hQ : MonPred p Q) : MonPred p (P + Q) :=
  fun e he ↦ (Finset.mem_union.mp (Finsupp.support_add (AddMonoidAlgebra.coeff_add P Q ▸ he))).elim
    (hP e) (hQ e)
private theorem monPred_neg {p} {P} (hP : MonPred p P) : MonPred p (-P) := fun e he ↦
  hP e (by rw [AddMonoidAlgebra.coeff_neg] at he; simpa using he)
private theorem monPred_sub {p} {P Q} (hP : MonPred p P) (hQ : MonPred p Q) : MonPred p (P - Q) :=
  sub_eq_add_neg P Q ▸ monPred_add hP (monPred_neg hQ)
private theorem monPred_mul {p₁ p₂ p₃} (hm : ∀ a b, p₁ a → p₂ b → p₃ (a + b)) {P Q}
    (hP : MonPred p₁ P) (hQ : MonPred p₂ Q) : MonPred p₃ (P * Q) := fun _ he ↦ by
  rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset P Q he)
    with ⟨_, h1, _, h2, rfl⟩
  exact hm _ _ (hP _ h1) (hQ _ h2)
private theorem monPred_pow {p} (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b)) {P}
    (hP : MonPred p P) : ∀ s : ℕ, MonPred p (P ^ s)
  | 0 => pow_zero P ▸ monPred_one h0
  | s + 1 => pow_succ P s ▸ monPred_mul hadd (monPred_pow h0 hadd hP s) hP

section GradedMonPred
variable {p : ℕ → (Fin 4 → ℤ) → Prop} (h0 : p 0 0) (hmono : ∀ {m n e}, m ≤ n → p m e → p n e)
  (hadd : ∀ {m n a b}, p m a → p n b → p (m + n) (a + b))
  {q2 qInv2 μ₁ μ₂ x : AddMonoidAlgebra ℤ (Fin 4 → ℤ)}

include h0 hadd in
private theorem monPred_coeffY1 (hqI : MonPred (p 0) qInv2) (hμ₂ : MonPred (p 0) μ₂) {k} {f}
    (hf : ∀ i j, MonPred (p k) (f i j)) (c d : ℕ) : MonPred (p k) (coeffY1 qInv2 μ₂ f c d) := by
  have hm0 := fun {P Q} (hP : MonPred (p 0) P) (hQ : MonPred (p k) Q) ↦
    monPred_mul (p₃ := p k) (fun _ _ ha hb ↦ by simpa using hadd ha hb) hP hQ
  rcases c with _ | c <;> rcases d with _ | d <;>
    simp only [coeffY1, pow_zero, one_mul, add_zero, zero_add]
  · intro _ he; simp at he
  · exact hf 0 d
  · exact hm0 hμ₂ (hf c 0)
  · exact monPred_add (hm0 (monPred_mul (fun _ _ ↦ hadd)
      (monPred_pow h0 (fun _ _ ↦ hadd) hqI (d + 1)) hμ₂) (hf c (d + 1))) (hf (c + 1) d)

include h0 hmono hadd in
private theorem monPred_coeffY2 (hqI : MonPred (p 0) qInv2) (hμ₁ : MonPred (p 0) μ₁)
    (hx : MonPred (p 1) x) {k} {f} (hf : ∀ i j, MonPred (p k) (f i j)) (c d : ℕ) :
    MonPred (p (k + 1)) (coeffY2 qInv2 μ₁ x f c d) := by
  have h1 := fun {P Q} (hP : MonPred (p 1) P) (hQ : MonPred (p k) Q) ↦
    monPred_mul (p₃ := p (k + 1)) (fun _ _ ha hb ↦ by rw [add_comm k 1]; exact hadd ha hb) hP hQ
  have h01 := fun {P Q} (hP : MonPred (p 1) P) (hQ : MonPred (p 0) Q) ↦
    monPred_mul (p₃ := p 1) (fun _ _ ha hb ↦ by simpa using hadd ha hb) hP hQ
  rcases c with _ | c <;> rcases d with _ | d <;>
    simp only [coeffY2, pow_zero, mul_one, add_zero, zero_add]
  · intro _ he; simp at he
  · exact h1 (h01 hx hμ₁) (hf 0 d)
  · exact fun e he ↦ hmono (Nat.le_succ k) (hf c 0 e he)
  · exact monPred_add (fun e he ↦ hmono (Nat.le_succ k) (hf c (d + 1) e he))
      (h1 (h01 (h01 hx (monPred_pow h0 (fun _ _ ↦ hadd) hqI (c + 1))) hμ₁) (hf (c + 1) d))

include h0 hmono hadd in
private theorem monPred_coeffABProd (hq2 : MonPred (p 0) q2) (hqI : MonPred (p 0) qInv2)
    (hμ₁ : MonPred (p 0) μ₁) (hμ₂ : MonPred (p 0) μ₂) (hx : MonPred (p 1) x) (m k i j : ℕ) :
    MonPred (p (m + k)) (coeffABProd q2 qInv2 μ₁ μ₂ x m k i j) := by
  have hB : ∀ k i j, MonPred (p k) (coeffBProd q2 qInv2 μ₁ μ₂ x k i j) := fun k ↦ by
    induction k with
    | zero =>
      intro i j; simp only [coeffBProd]
      split_ifs; · exact monPred_one h0
      · intro _ h; simp at h
    | succ k ih =>
      intro i j; simp only [coeffBProd]
      exact monPred_sub (fun e he ↦ hmono (Nat.le_succ k) (monPred_mul (p₃ := p k)
          (fun _ _ ha hb ↦ by simpa using hadd ha hb) hμ₂
          (monPred_coeffY1 h0 hadd hqI hμ₂ ih i j) e he))
        (monPred_mul (p₃ := p (k + 1)) (fun _ _ ha hb ↦ by simpa using hadd ha hb)
          (monPred_pow h0 (fun _ _ ↦ hadd) hq2 k) (monPred_coeffY2 h0 hmono hadd hqI hμ₁ hx ih i j))
  induction m generalizing i j with
  | zero => simpa [coeffABProd] using hB k i j
  | succ m ih =>
    simp only [coeffABProd, Nat.succ_add, Nat.succ_eq_add_one]
    exact monPred_sub
      (monPred_mul (p₃ := p (m + k + 1))
        (fun _ _ ha hb ↦ by rw [add_comm (m + k) 1]; exact hadd ha hb)
        (monPred_mul (p₃ := p 1) (fun _ _ ha hb ↦ by simpa using hadd ha hb)
          (monPred_pow h0 (fun _ _ ↦ hadd) hq2 m) hx) (monPred_coeffY1 h0 hadd hqI hμ₂ ih i j))
      (monPred_mul (p₃ := p (m + k + 1)) (fun _ _ ha hb ↦ by simpa using hadd ha hb)
        hμ₁ (monPred_coeffY2 h0 hmono hadd hqI hμ₁ hx ih i j))

include h0 hmono hadd in
private theorem monPred_rMatrixNumCoeff (hq2 : MonPred (p 0) q2) (hqI : MonPred (p 0) qInv2)
    (hμ₁ : MonPred (p 0) μ₁) (hμ₂ : MonPred (p 0) μ₂) (hx : MonPred (p 1) x) (a b c d : ℕ) :
    MonPred (p (a + b)) (rMatrixNumCoeff q2 qInv2 μ₁ μ₂ x a b c d) :=
  monPred_mul (p₃ := p (a + b)) (fun _ _ ha hb ↦ by simpa using hadd ha hb)
    (monPred_mul (fun _ _ ↦ hadd) (monPred_pow h0 (fun _ _ ↦ hadd) (monPred_neg (monPred_one h0)) a)
      (monPred_pow h0 (fun _ _ ↦ hadd) hq2 (a * b)))
    (monPred_coeffABProd h0 hmono hadd hq2 hqI hμ₁ hμ₂ hx a b c d)
end GradedMonPred

/-- Every monomial in `rMatrixNumLaurent a b c d` has nonnegative exponents in `(x, μ₁, μ₂)` and
an even integer exponent in `q` (i.e. it lies in `ℤ[x, q^{±2}, μ₁, μ₂]`). -/
theorem mem_support_rMatrixNumLaurent (a b c d : ℕ) {e : Fin 4 → ℤ}
    (he : e ∈ (rMatrixNumLaurent a b c d).coeff.support) :
    0 ≤ e 0 ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3 :=
  monPred_rMatrixNumCoeff (p := fun _ e ↦ 0 ≤ e 0 ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3)
    ⟨le_rfl, dvd_zero 2, le_rfl, le_rfl⟩ (fun _ h ↦ h)
    (fun h1 h2 ↦ ⟨add_nonneg h1.1 h2.1, dvd_add h1.2.1 h2.2.1,
      add_nonneg h1.2.2.1 h2.2.2.1, add_nonneg h1.2.2.2 h2.2.2.2⟩)
    (monPred_lMon 1 2 (by decide)) (monPred_lMon 1 (-2) (by decide))
    (monPred_lMon 2 1 (by decide)) (monPred_lMon 3 1 (by decide))
    (monPred_lMon 0 1 (by decide)) a b c d e he

private theorem laurentEval4_mul_of_nonneg {v : Fin 4 → ℂ} (h1 : v 1 ≠ 0) {P Q}
    (h0 : v 0 ≠ 0 ∨ MonPred (fun e ↦ 0 ≤ e 0) P ∧ MonPred (fun e ↦ 0 ≤ e 0) Q)
    (hP : MonPred (fun e ↦ 0 ≤ e 2 ∧ 0 ≤ e 3) P) (hQ : MonPred (fun e ↦ 0 ≤ e 2 ∧ 0 ≤ e 3) Q) :
    laurentEval4 v (P * Q) = laurentEval4 v P * laurentEval4 v Q := by
  have hz : ∀ (z : ℂ) {m n : ℤ}, 0 ≤ m → 0 ≤ n → z ^ (m + n) = z ^ m * z ^ n := by
    intro z m n hm hn; lift m to ℕ using hm; lift n to ℕ using hn; norm_cast; exact pow_add z m n
  have hev : ∀ R : AddMonoidAlgebra ℤ (Fin 4 → ℤ),
      laurentEval4 v R = ∑ e ∈ R.coeff.support, (R.coeff e : ℂ) * ∏ i : Fin 4, v i ^ e i :=
    fun R ↦ by simp [laurentEval4, AddMonoidAlgebra.liftNC, Finsupp.sum]
  rw [AddMonoidAlgebra.mul_def, Finsupp.sum, map_sum, hev P, hev Q, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
  rw [laurentEval4_single, Int.cast_mul, show (∏ i : Fin 4, v i ^ (e₁ + e₂) i) =
    (∏ i : Fin 4, v i ^ e₁ i) * (∏ i : Fin 4, v i ^ e₂ i) by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      fin_cases i
      · exact h0.elim (fun hv0 ↦ zpow_add₀ hv0 _ _) (fun h ↦ hz _ (h.1 e₁ he₁) (h.2 e₂ he₂))
      · exact zpow_add₀ h1 _ _
      · exact hz _ (hP e₁ he₁).1 (hQ e₂ he₂).1
      · exact hz _ (hP e₁ he₁).2 (hQ e₂ he₂).2]
  ring

private theorem laurentEval4_lMon (v : Fin 4 → ℂ) (j : Fin 4) (k : ℤ) :
    laurentEval4 v (lMon j k) = v j ^ k := by
  rw [lMon, laurentEval4_single, Int.cast_one, one_mul, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem laurentEval4_rMatrixNumCoeff {v : Fin 4 → ℂ} (h1 : v 1 ≠ 0)
    {p : (Fin 4 → ℤ) → Prop} (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b))
    (hp23 : ∀ e, p e → 0 ≤ e 2 ∧ 0 ≤ e 3) (hp0 : v 0 ≠ 0 ∨ ∀ e, p e → 0 ≤ e 0)
    {q2 qInv2 μ₁ μ₂ x} (hq2 : MonPred p q2) (hqI : MonPred p qInv2) (hμ₁ : MonPred p μ₁)
    (hμ₂ : MonPred p μ₂) (hx : MonPred p x) (a b c d : ℕ) :
    laurentEval4 v (rMatrixNumCoeff q2 qInv2 μ₁ μ₂ x a b c d) =
      rMatrixNumCoeff (laurentEval4 v q2) (laurentEval4 v qInv2) (laurentEval4 v μ₁)
        (laurentEval4 v μ₂) (laurentEval4 v x) a b c d := by
  have hm := fun {P Q} (hP : MonPred p P) (hQ : MonPred p Q) ↦
    laurentEval4_mul_of_nonneg h1
      (hp0.imp id fun h ↦ ⟨fun e he ↦ h e (hP e he), fun e he ↦ h e (hQ e he)⟩)
      (fun e he ↦ hp23 e (hP e he)) (fun e he ↦ hp23 e (hQ e he))
  have hpow : ∀ {P}, MonPred p P → ∀ s : ℕ, laurentEval4 v (P ^ s) = laurentEval4 v P ^ s := by
    intro P hP s; induction s with
    | zero => rw [pow_zero, pow_zero, AddMonoidAlgebra.one_def, laurentEval4_single]; simp
    | succ s ih => rw [pow_succ, pow_succ, hm (monPred_pow h0 hadd hP s) hP, ih]
  have hY1 : ∀ {f : ℕ → ℕ → AddMonoidAlgebra ℤ (Fin 4 → ℤ)}, (∀ i j, MonPred p (f i j)) →
      ∀ i j, laurentEval4 v (coeffY1 qInv2 μ₂ f i j) =
        coeffY1 (laurentEval4 v qInv2) (laurentEval4 v μ₂) (fun r s ↦ laurentEval4 v (f r s))
          i j := fun hf i j ↦ by
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [coeffY1, map_zero, map_add,
      pow_zero, one_mul, add_zero, zero_add]
    · exact hm hμ₂ (hf i 0)
    · rw [hm (monPred_mul hadd (monPred_pow h0 hadd hqI (j + 1)) hμ₂) (hf i (j + 1)),
        hm (monPred_pow h0 hadd hqI (j + 1)) hμ₂, hpow hqI (j + 1)]
  have hY2 : ∀ {f : ℕ → ℕ → AddMonoidAlgebra ℤ (Fin 4 → ℤ)}, (∀ i j, MonPred p (f i j)) →
      ∀ i j, laurentEval4 v (coeffY2 qInv2 μ₁ x f i j) =
        coeffY2 (laurentEval4 v qInv2) (laurentEval4 v μ₁) (laurentEval4 v x)
          (fun r s ↦ laurentEval4 v (f r s)) i j := fun hf i j ↦ by
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [coeffY2, map_zero, map_add,
      pow_zero, mul_one, add_zero, zero_add]
    · rw [hm (monPred_mul hadd hx hμ₁) (hf 0 j), hm hx hμ₁]
    · rw [hm (monPred_mul hadd (monPred_mul hadd hx (monPred_pow h0 hadd hqI (i + 1))) hμ₁)
          (hf (i + 1) j), hm (monPred_mul hadd hx (monPred_pow h0 hadd hqI (i + 1))) hμ₁,
        hm hx (monPred_pow h0 hadd hqI (i + 1)), hpow hqI (i + 1)]
  have hY1m := fun {f : ℕ → ℕ → AddMonoidAlgebra ℤ (Fin 4 → ℤ)} (hf : ∀ i j, MonPred p (f i j)) ↦
    monPred_coeffY1 (p := fun _ ↦ p) (k := 0) h0 (fun h1 h2 ↦ hadd _ _ h1 h2) hqI hμ₂ hf
  have hY2m := fun {f : ℕ → ℕ → AddMonoidAlgebra ℤ (Fin 4 → ℤ)} (hf : ∀ i j, MonPred p (f i j)) ↦
    monPred_coeffY2 (p := fun _ ↦ p) (k := 0) h0 (fun _ h ↦ h) (fun h1 h2 ↦ hadd _ _ h1 h2)
      hqI hμ₁ hx hf
  have hABm := fun m k i j ↦ monPred_coeffABProd (p := fun _ ↦ p) h0 (fun _ h ↦ h)
    (fun h1 h2 ↦ hadd _ _ h1 h2) hq2 hqI hμ₁ hμ₂ hx m k i j
  have hBm : ∀ k i j, MonPred p (coeffBProd q2 qInv2 μ₁ μ₂ x k i j) := hABm 0
  have hB : ∀ k i j, laurentEval4 v (coeffBProd q2 qInv2 μ₁ μ₂ x k i j) =
      coeffBProd (laurentEval4 v q2) (laurentEval4 v qInv2) (laurentEval4 v μ₁)
        (laurentEval4 v μ₂) (laurentEval4 v x) k i j := by
    intro k; induction k with
    | zero =>
      intro i j; simp only [coeffBProd]
      split_ifs; · rw [AddMonoidAlgebra.one_def, laurentEval4_single]; simp
      · simp
    | succ k ih =>
      intro i j; simp only [coeffBProd, map_sub]
      rw [hm hμ₂ (hY1m (hBm k) i j), hm (monPred_pow h0 hadd hq2 k) (hY2m (hBm k) i j),
        hpow hq2 k, hY1 (hBm k), hY2 (hBm k)]
      simp only [show (fun i j ↦ laurentEval4 v (coeffBProd q2 qInv2 μ₁ μ₂ x k i j)) = _ from
        funext fun i ↦ funext (ih i)]
  have hAB : ∀ m k i j, laurentEval4 v (coeffABProd q2 qInv2 μ₁ μ₂ x m k i j) =
      coeffABProd (laurentEval4 v q2) (laurentEval4 v qInv2) (laurentEval4 v μ₁)
        (laurentEval4 v μ₂) (laurentEval4 v x) m k i j := by
    intro m; induction m with
    | zero => exact hB
    | succ m ih =>
      intro k i j; simp only [coeffABProd, map_sub]
      rw [hm (monPred_mul hadd (monPred_pow h0 hadd hq2 m) hx) (hY1m (hABm m k) i j),
        hm (monPred_pow h0 hadd hq2 m) hx, hpow hq2 m, hm hμ₁ (hY2m (hABm m k) i j),
        hY1 (hABm m k), hY2 (hABm m k)]
      simp only [show (fun i j ↦ laurentEval4 v (coeffABProd q2 qInv2 μ₁ μ₂ x m k i j)) = _ from
        funext fun i ↦ funext (ih k i)]
  rw [rMatrixNumCoeff, hm (monPred_mul hadd (monPred_pow h0 hadd (monPred_neg (monPred_one h0)) a)
      (monPred_pow h0 hadd hq2 (a * b))) (hABm a b c d),
    hm (monPred_pow h0 hadd (monPred_neg (monPred_one h0)) a) (monPred_pow h0 hadd hq2 (a * b)),
    hpow (monPred_neg (monPred_one h0)) a, hpow hq2 (a * b), hAB, map_neg,
    AddMonoidAlgebra.one_def, laurentEval4_single]; simp [rMatrixNumCoeff]

/-- Evaluating `rMatrixNumLaurent a b c d` at `(x, q, μ₁, μ₂)` recovers `rMatrixNumEntry` for all
`(x, μ₁, μ₂) ∈ ℂ³` and `q ≠ 0` (requiring no nonzero assumption on `x`, `μ₁`, or `μ₂`). -/
theorem laurentEval4_rMatrixNumLaurent {q μ₁ μ₂ x : ℂ} (hq : q ≠ 0) (a b c d : ℕ) :
    laurentEval4 ![x, q, μ₁, μ₂] (rMatrixNumLaurent a b c d) =
      rMatrixNumEntry q μ₁ μ₂ x a b c d := by
  rw [rMatrixNumLaurent, laurentEval4_rMatrixNumCoeff (v := ![x, q, μ₁, μ₂]) hq
    (p := fun e ↦ 0 ≤ e 0 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3) ⟨le_rfl, le_rfl, le_rfl⟩
    (fun _ _ h1 h2 ↦ ⟨add_nonneg h1.1 h2.1, add_nonneg h1.2.1 h2.2.1, add_nonneg h1.2.2 h2.2.2⟩)
    (fun _ h ↦ h.2) (Or.inr fun _ h ↦ h.1) (monPred_lMon 1 2 (by decide))
    (monPred_lMon 1 (-2) (by decide)) (monPred_lMon 2 1 (by decide))
    (monPred_lMon 3 1 (by decide)) (monPred_lMon 0 1 (by decide))]
  simp only [laurentEval4_lMon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, zpow_one, zpow_neg, inv_pow, rMatrixNumEntry]; rfl

/-- Scalar denominator `∏_{s=0}^{r-1} (μ₁ μ₂ x - q^{2s})` of `(R_{μ₁, μ₂}(x))⁻¹`. -/
def rMatrixInvDenom (q μ₁ μ₂ x : ℂ) (r : ℕ) : ℂ :=
  ∏ s ∈ Finset.range r, (μ₁ * μ₂ * x - (q ^ 2) ^ s)
theorem rMatrixInvDenom_def (q μ₁ μ₂ x : ℂ) (r : ℕ) :
    rMatrixInvDenom q μ₁ μ₂ x r = ∏ s ∈ Finset.range r, (μ₁ * μ₂ * x - (q ^ 2) ^ s) := by rfl

/-- Integer-coefficient polynomial in `(x, μ₁, μ₂)` and Laurent polynomial in `q^2` for the
numerator of `(R_{μ₁, μ₂}(x))⁻¹ = R^{(2,1)}(x⁻¹)`. -/
noncomputable def rMatrixInvNumLaurent (a b c d : ℕ) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  lMon 0 ((a + b : ℕ) : ℤ) *
    rMatrixNumCoeff (lMon 1 2) (lMon 1 (-2)) (lMon 3 1) (lMon 2 1) (lMon 0 (-1)) b a d c
theorem rMatrixInvNumLaurent_def (a b c d : ℕ) : rMatrixInvNumLaurent a b c d =
    AddMonoidAlgebra.single (Pi.single 0 ((a + b : ℕ) : ℤ)) 1 *
      rMatrixNumCoeff (AddMonoidAlgebra.single (Pi.single 1 (2 : ℤ)) 1)
        (AddMonoidAlgebra.single (Pi.single 1 (-2 : ℤ)) 1)
        (AddMonoidAlgebra.single (Pi.single 3 (1 : ℤ)) 1)
        (AddMonoidAlgebra.single (Pi.single 2 (1 : ℤ)) 1)
        (AddMonoidAlgebra.single (Pi.single 0 (-1 : ℤ)) 1) b a d c := by rfl

/-- Every monomial in `rMatrixInvNumLaurent a b c d` has nonnegative exponents in `(x, μ₁, μ₂)`
and an even integer exponent in `q` (i.e. it lies in `ℤ[x, q^{±2}, μ₁, μ₂]`). -/
theorem mem_support_rMatrixInvNumLaurent (a b c d : ℕ) {e : Fin 4 → ℤ}
    (he : e ∈ (rMatrixInvNumLaurent a b c d).coeff.support) :
    0 ≤ e 0 ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3 :=
  monPred_mul (p₁ := fun e ↦ e 0 = ((a + b : ℕ) : ℤ) ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3)
    (p₂ := fun e ↦ -((b + a : ℕ) : ℤ) ≤ e 0 ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3)
    (p₃ := fun e ↦ 0 ≤ e 0 ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3)
    (fun _ _ h1 h2 ↦ ⟨by simp only [Pi.add_apply]; omega, dvd_add h1.2.1 h2.2.1,
      add_nonneg h1.2.2.1 h2.2.2.1, add_nonneg h1.2.2.2 h2.2.2.2⟩)
    (monPred_lMon 0 ((a + b : ℕ) : ℤ) ⟨by simp, by simp [Pi.single_eq_of_ne],
      by simp [Pi.single_eq_of_ne], by simp [Pi.single_eq_of_ne]⟩)
    (monPred_rMatrixNumCoeff (p := fun k e ↦ -(k : ℤ) ≤ e 0 ∧ 2 ∣ e 1 ∧ 0 ≤ e 2 ∧ 0 ≤ e 3)
      ⟨by simp, dvd_zero 2, le_rfl, le_rfl⟩
      (fun hle h ↦ ⟨le_trans (by omega) h.1, h.2⟩)
      (fun h1 h2 ↦ ⟨by simp only [Pi.add_apply]; omega, dvd_add h1.2.1 h2.2.1,
        add_nonneg h1.2.2.1 h2.2.2.1, add_nonneg h1.2.2.2 h2.2.2.2⟩)
      (monPred_lMon 1 2 (by decide)) (monPred_lMon 1 (-2) (by decide))
      (monPred_lMon 3 1 (by decide)) (monPred_lMon 2 1 (by decide))
      (monPred_lMon 0 (-1) (by decide)) b a d c) e he

/-- Rational Laurent-polynomial form of the matrix entries of `(R_{μ₁, μ₂}(x))⁻¹` (requiring no
nonzero assumption on `μ₁` or `μ₂`). -/
theorem rMatrixEntry_inv_eq_laurent {q μ₁ μ₂ x : ℂ} (hq : q ≠ 0) (hx : x ≠ 0) (a b c d : ℕ) :
    rMatrixEntry q μ₂ μ₁ x⁻¹ b a d c =
      laurentEval4 ![x, q, μ₁, μ₂] (rMatrixInvNumLaurent a b c d) /
        rMatrixInvDenom q μ₁ μ₂ x (a + b) := by
  have h23 := monPred_rMatrixNumCoeff (p := fun _ e ↦ 0 ≤ e 2 ∧ 0 ≤ e 3) ⟨le_rfl, le_rfl⟩
    (fun _ h ↦ h) (fun h1 h2 ↦ ⟨add_nonneg h1.1 h2.1, add_nonneg h1.2 h2.2⟩)
    (monPred_lMon 1 2 (by decide)) (monPred_lMon 1 (-2) (by decide))
    (monPred_lMon 3 1 (by decide)) (monPred_lMon 2 1 (by decide))
    (monPred_lMon 0 (-1) (by decide)) b a d c
  have hnum : laurentEval4 ![x, q, μ₁, μ₂] (rMatrixInvNumLaurent a b c d) =
      x ^ (a + b) * rMatrixNumEntry q μ₂ μ₁ x⁻¹ b a d c := by
    rw [rMatrixInvNumLaurent, laurentEval4_mul_of_nonneg hq (Or.inl hx)
      (monPred_lMon 0 ((a + b : ℕ) : ℤ)
        ⟨by simp [Pi.single_eq_of_ne], by simp [Pi.single_eq_of_ne]⟩) h23,
      laurentEval4_rMatrixNumCoeff (v := ![x, q, μ₁, μ₂]) hq
        (p := fun e ↦ 0 ≤ e 2 ∧ 0 ≤ e 3) ⟨le_rfl, le_rfl⟩
        (fun _ _ h1 h2 ↦ ⟨add_nonneg h1.1 h2.1, add_nonneg h1.2 h2.2⟩) (fun _ h ↦ h) (Or.inl hx)
        (monPred_lMon 1 2 (by decide)) (monPred_lMon 1 (-2) (by decide))
        (monPred_lMon 3 1 (by decide)) (monPred_lMon 2 1 (by decide))
        (monPred_lMon 0 (-1) (by decide))]
    simp only [laurentEval4_lMon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, zpow_natCast, zpow_one, zpow_neg, inv_pow, rMatrixNumEntry]; rfl
  have hden : rMatrixInvDenom q μ₁ μ₂ x (a + b) =
      x ^ (a + b) * rMatrixDenom q μ₂ μ₁ x⁻¹ (b + a) := by
    rw [add_comm b a, rMatrixInvDenom, rMatrixDenom,
      show x ^ (a + b) = ∏ _s ∈ Finset.range (a + b), x by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ by linear_combination ((q ^ 2) ^ s) * mul_inv_cancel₀ hx
  rw [hnum, hden, rMatrixEntry, mul_div_mul_left _ _ (pow_ne_zero (a + b) hx)]

end RMatrixLaurentPoly

/-! ### Part 3: Embedding `R^{(a, b)}(x)` into the `n`-Fold Tensor Product and Weight Space -/

section TensorEmbedding
variable {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}

/-- The trigonometric `R`-matrix `R^{(a, b)}(x)` acting on factors `(a, b)` of `VermaTensor q μ`. -/
noncomputable def rMatrixOnTensor (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (a b : Fin n) (_hab : a ≠ b)
    (x : ℂ) : Module.End ℂ (VermaTensor q μ) :=
  (vermaTensorBasis hq hμ).constr ℂ fun rv ↦
    ∑ c ∈ Finset.range (rv a + rv b + 1),
      rMatrixEntry q (μ a) (μ b) x (rv a) (rv b) c (rv a + rv b - c) •
        vermaTensorVec q μ (Function.update (Function.update rv a c) b (rv a + rv b - c))

theorem rMatrixOnTensor_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (a b : Fin n) (hab : a ≠ b) (x : ℂ) :
    rMatrixOnTensor hq hμ a b hab x = (vermaTensorBasis hq hμ).constr ℂ fun rv ↦
      ∑ c ∈ Finset.range (rv a + rv b + 1),
        rMatrixEntry q (μ a) (μ b) x (rv a) (rv b) c (rv a + rv b - c) •
          vermaTensorVec q μ (Function.update (Function.update rv a c) b (rv a + rv b - c)) := by
  rfl
@[simp]
theorem rMatrixOnTensor_vec (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (a b : Fin n) (hab : a ≠ b) (x : ℂ)
    (rv : Fin n → ℕ) :
    rMatrixOnTensor hq hμ a b hab x (vermaTensorVec q μ rv) =
      ∑ c ∈ Finset.range (rv a + rv b + 1),
        rMatrixEntry q (μ a) (μ b) x (rv a) (rv b) c (rv a + rv b - c) •
          vermaTensorVec q μ (Function.update (Function.update rv a c) b (rv a + rv b - c)) := by
  rw [← vermaTensorBasis_apply hq hμ rv, rMatrixOnTensor, Module.Basis.constr_basis]

private theorem sum_update_pair (rv : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) {c : ℕ}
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

/-- `rMatrixOnTensor` preserves every weight subspace `WeightSpace q μ r`. -/
theorem rMatrixOnTensor_mapsTo_weightSpace (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (a b : Fin n) (hab : a ≠ b) (x : ℂ) :
    ∀ v ∈ WeightSpace q μ r, rMatrixOnTensor hq hμ a b hab x v ∈ WeightSpace q μ r := by
  intro v hv; rw [WeightSpace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
  rintro _ ⟨idx, rfl⟩; rw [rMatrixOnTensor_vec]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ ?_
  exact vermaTensorVec_mem_weightSpace
    ((sum_update_pair idx.1 hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).trans idx.2)

/-- Restriction of `R^{(a, b)}(x)` to the weight subspace `WeightSpace q μ r`. -/
noncomputable def rMatrixOnWeight (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a b : Fin n)
    (hab : a ≠ b) (x : ℂ) : Module.End ℂ (WeightSpace q μ r) :=
  LinearMap.restrict (rMatrixOnTensor hq hμ a b hab x)
    (rMatrixOnTensor_mapsTo_weightSpace hq hμ r a b hab x)
theorem rMatrixOnWeight_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a b : Fin n) (hab : a ≠ b)
    (x : ℂ) : rMatrixOnWeight hq hμ r a b hab x =
      LinearMap.restrict (rMatrixOnTensor hq hμ a b hab x)
        (rMatrixOnTensor_mapsTo_weightSpace hq hμ r a b hab x) := by rfl
@[simp]
theorem rMatrixOnWeight_coe (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a b : Fin n) (hab : a ≠ b)
    (x : ℂ) (v : WeightSpace q μ r) :
    (rMatrixOnWeight hq hμ r a b hab x v : VermaTensor q μ) =
      rMatrixOnTensor hq hμ a b hab x (v : VermaTensor q μ) := by rfl
theorem rMatrixOnWeight_basis_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a b : Fin n)
    (hab : a ≠ b) (x : ℂ) (idx : WeightIdx n r) :
    (rMatrixOnWeight hq hμ r a b hab x (weightSpaceBasis hq hμ r idx) : VermaTensor q μ) =
      ∑ c ∈ Finset.range (idx.1 a + idx.1 b + 1),
        rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) c (idx.1 a + idx.1 b - c) •
          vermaTensorVec q μ
            (Function.update (Function.update idx.1 a c) b (idx.1 a + idx.1 b - c)) := by simp

/-- Operators `R^{(a, b)}(x)` and `R^{(c, d)}(y)` acting on disjoint tensor factors commute. -/
theorem rMatrixOnTensor_comm_of_disjoint (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (x y : ℂ) :
    rMatrixOnTensor hq hμ a b hab x ∘ₗ rMatrixOnTensor hq hμ c d hcd y =
      rMatrixOnTensor hq hμ c d hcd y ∘ₗ rMatrixOnTensor hq hμ a b hab x := by
  apply (vermaTensorBasis hq hμ).ext; intro rv
  simp only [LinearMap.comp_apply, vermaTensorBasis_apply, rMatrixOnTensor_vec, map_sum,
    map_smul, Finset.smul_sum, smul_smul, Function.update_of_ne had, Function.update_of_ne hac,
    Function.update_of_ne hbd, Function.update_of_ne hbc, Function.update_of_ne had.symm,
    Function.update_of_ne hac.symm, Function.update_of_ne hbd.symm, Function.update_of_ne hbc.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]; congr 2
  rw [Function.update_comm had.symm, Function.update_comm hac.symm,
    Function.update_comm hbd.symm, Function.update_comm hbc.symm]

/-- Disjoint `R`-matrices commute on every weight subspace `WeightSpace q μ r`. -/
theorem rMatrixOnWeight_comm_of_disjoint (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (x y : ℂ) :
    rMatrixOnWeight hq hμ r a b hab x ∘ₗ rMatrixOnWeight hq hμ r c d hcd y =
      rMatrixOnWeight hq hμ r c d hcd y ∘ₗ rMatrixOnWeight hq hμ r a b hab x := by
  ext v; simpa using LinearMap.congr_fun
    (rMatrixOnTensor_comm_of_disjoint hq hμ hab hcd hac had hbc hbd x y) (v : VermaTensor q μ)

/-- Matrix-entry form of unitarity for `R_{μ₁, μ₂}(x)` and `R^{(2,1)}_{μ₂, μ₁}(x⁻¹)`. -/
theorem rMatrixEntry_unitarity {μ₁ μ₂ x : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (hx : x ≠ 0) {r a b l : ℕ} (hab : a + b ≤ r) (hl : l ≤ a + b)
    (hd1 : rMatrixDenom q μ₁ μ₂ x r ≠ 0) (hd2 : rMatrixDenom q μ₂ μ₁ x⁻¹ r ≠ 0) :
    ∑ k ∈ Finset.range (a + b + 1),
        rMatrixEntry q μ₂ μ₁ x⁻¹ b a k (a + b - k) *
          rMatrixEntry q μ₁ μ₂ x (a + b - k) k l (a + b - l) =
      if l = a then 1 else 0 := by
  have hrepr := congrArg ((vermaPairBasis hq hμ₁ hμ₂).coord (l, a + b - l))
    (rMatrix_comp_rMatrix21 hq hμ₁ hμ₂ hx r hd1 hd2 a b hab)
  have hrhs : (vermaPairBasis hq hμ₁ hμ₂).coord (l, a + b - l)
        (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) = if l = a then 1 else 0 := by
    rw [Module.Basis.coord_apply, repr_tmul_pair hq hμ₁ hμ₂]
    by_cases hla : l = a
    · subst hla; simp
    · simp [hla, Ne.symm hla]
  rw [hrhs] at hrepr
  rw [← hrepr, rMatrix21_tmul, rMatrix_tmul_eq_sum, map_sum, map_sum, map_sum, add_comm b a]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, TensorProduct.comm_tmul, map_smul, map_smul, smul_eq_mul,
      Module.Basis.coord_apply, vermaPairBasis_repr_rMatrix]

/-- Unitarity on weight subspaces: `R^{(a,b)}(x) ∘ R^{(b,a)}(x⁻¹) = 1` on `WeightSpace q μ r`. -/
theorem rMatrixOnWeight_unitarity (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) {a b : Fin n}
    (hab : a ≠ b) {x : ℂ} (hx : x ≠ 0) (hd1 : rMatrixDenom q (μ a) (μ b) x r ≠ 0)
    (hd2 : rMatrixDenom q (μ b) (μ a) x⁻¹ r ≠ 0) :
    rMatrixOnWeight hq hμ r a b hab x ∘ₗ rMatrixOnWeight hq hμ r b a hab.symm x⁻¹ = 1 := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx; apply Subtype.ext
  have hab_le : idx.1 a + idx.1 b ≤ r := by
    have hsum := idx.2
    have h1 := Finset.add_sum_erase Finset.univ idx.1 (Finset.mem_univ a)
    have h2 := Finset.add_sum_erase (Finset.univ.erase a) idx.1
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    omega
  simp only [LinearMap.comp_apply, one_apply_eq_self, rMatrixOnWeight_coe,
    weightSpaceBasis_apply, rMatrixOnTensor_vec, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Function.update_self, Function.update_of_ne hab.symm, Function.update_idem]
  rw [add_comm (idx.1 b) (idx.1 a)]
  have hinner : ∀ k ∈ Finset.range (idx.1 a + idx.1 b + 1),
      (∑ l ∈ Finset.range (idx.1 a + idx.1 b - k + k + 1),
        (rMatrixEntry q (μ b) (μ a) x⁻¹ (idx.1 b) (idx.1 a) k (idx.1 a + idx.1 b - k) *
          rMatrixEntry q (μ a) (μ b) x (idx.1 a + idx.1 b - k) k l
            (idx.1 a + idx.1 b - k + k - l)) • vermaTensorVec q μ
          (Function.update (Function.update (Function.update idx.1 b k) a l)
            b (idx.1 a + idx.1 b - k + k - l))) =
      ∑ l ∈ Finset.range (idx.1 a + idx.1 b + 1),
        (rMatrixEntry q (μ b) (μ a) x⁻¹ (idx.1 b) (idx.1 a) k (idx.1 a + idx.1 b - k) *
          rMatrixEntry q (μ a) (μ b) x (idx.1 a + idx.1 b - k) k l (idx.1 a + idx.1 b - l)) •
          vermaTensorVec q μ
            (Function.update (Function.update idx.1 a l) b (idx.1 a + idx.1 b - l)) := fun k hk ↦ by
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Function.update_comm hab.symm, Function.update_idem, Function.update_comm hab]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.sum_congr rfl fun l hl ↦ by
    rw [← Finset.sum_smul, rMatrixEntry_unitarity hq (hμ a) (hμ b) hx hab_le
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hd1 hd2],
    Finset.sum_eq_single (idx.1 a) (fun _ _ hla ↦ by simp [hla])
      (fun hna ↦ absurd (Finset.mem_range.mpr (by omega)) hna)]
  simp

/-- Canonical linear equivalence `VermaTensor q ![μ₁, μ₂] ≃ₗ[ℂ] M_{μ₁} ⊗ M_{μ₂}`. -/
noncomputable def vermaTensorTwoEquiv {μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    VermaTensor q ![μ₁, μ₂] ≃ₗ[ℂ] VermaPair q μ₁ μ₂ :=
  (vermaTensorBasis hq (fun j : Fin 2 ↦ by fin_cases j <;> assumption)).equiv
    (vermaPairBasis hq hμ₁ hμ₂) (finTwoArrowEquiv ℕ)
theorem vermaTensorTwoEquiv_def {μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    vermaTensorTwoEquiv hq hμ₁ hμ₂ =
      (vermaTensorBasis hq (fun j : Fin 2 ↦ by fin_cases j <;> assumption)).equiv
        (vermaPairBasis hq hμ₁ hμ₂) (finTwoArrowEquiv ℕ) := by rfl
@[simp]
theorem vermaTensorTwoEquiv_vec {μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (rv : Fin 2 → ℕ) :
    vermaTensorTwoEquiv hq hμ₁ hμ₂ (vermaTensorVec q ![μ₁, μ₂] rv) =
      vec q μ₁ (rv 0) ⊗ₜ[ℂ] vec q μ₂ (rv 1) := by
  have hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  rw [← vermaTensorBasis_apply hq hμ rv, vermaTensorTwoEquiv, Module.Basis.equiv_apply]
  exact vermaPairBasis_apply hq hμ₁ hμ₂ (rv 0) (rv 1)
@[simp]
theorem vermaTensorTwoEquiv_symm_tmul {μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (a b : ℕ) :
    (vermaTensorTwoEquiv hq hμ₁ hμ₂).symm (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      vermaTensorVec q ![μ₁, μ₂] ![a, b] := by
  apply (vermaTensorTwoEquiv hq hμ₁ hμ₂).injective; simp

/-- Compatibility of `rMatrixOnTensor` for `(0, 1)` with binary `rMatrix`. -/
theorem vermaTensorTwoEquiv_rMatrixOnTensor_zero_one {μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0)
    (hμ₂ : μ₂ ≠ 0) (x : ℂ) (v : VermaTensor q ![μ₁, μ₂]) :
    vermaTensorTwoEquiv hq hμ₁ hμ₂
        (rMatrixOnTensor hq (fun j : Fin 2 ↦ by fin_cases j <;> assumption) 0 1 (by decide) x v) =
      rMatrix hq hμ₁ hμ₂ x (vermaTensorTwoEquiv hq hμ₁ hμ₂ v) := by
  have hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  suffices h : (vermaTensorTwoEquiv hq hμ₁ hμ₂).toLinearMap ∘ₗ
      rMatrixOnTensor hq hμ 0 1 (by decide) x =
      rMatrix hq hμ₁ hμ₂ x ∘ₗ (vermaTensorTwoEquiv hq hμ₁ hμ₂).toLinearMap from
    LinearMap.congr_fun h v
  apply (vermaTensorBasis hq hμ).ext; intro rv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, vermaTensorBasis_apply,
    rMatrixOnTensor_vec, vermaTensorTwoEquiv_vec, rMatrix_tmul_eq_sum, map_sum, map_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Compatibility of `rMatrixOnTensor` for `(1, 0)` with binary `rMatrix21`. -/
theorem vermaTensorTwoEquiv_rMatrixOnTensor_one_zero {μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0)
    (hμ₂ : μ₂ ≠ 0) (x : ℂ) (v : VermaTensor q ![μ₁, μ₂]) :
    vermaTensorTwoEquiv hq hμ₁ hμ₂
        (rMatrixOnTensor hq (fun j : Fin 2 ↦ by fin_cases j <;> assumption) 1 0 (by decide) x v) =
      rMatrix21 hq hμ₁ hμ₂ x (vermaTensorTwoEquiv hq hμ₁ hμ₂ v) := by
  have hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  suffices h : (vermaTensorTwoEquiv hq hμ₁ hμ₂).toLinearMap ∘ₗ
      rMatrixOnTensor hq hμ 1 0 (by decide) x =
      rMatrix21 hq hμ₁ hμ₂ x ∘ₗ (vermaTensorTwoEquiv hq hμ₁ hμ₂).toLinearMap from
    LinearMap.congr_fun h v
  apply (vermaTensorBasis hq hμ).ext; intro rv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, vermaTensorBasis_apply,
    rMatrixOnTensor_vec, vermaTensorTwoEquiv_vec, rMatrix21_tmul, rMatrix_tmul_eq_sum,
    map_sum, map_smul, TensorProduct.comm_tmul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp
end TensorEmbedding
end
end Papers.arxiv_2609_17742
