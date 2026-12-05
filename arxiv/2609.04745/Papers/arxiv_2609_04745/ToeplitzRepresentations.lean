module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04745.ToeplitzAlgebra
public import PaperLib.LinearAlgebra.Matrix.RcfMatrix
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import PaperLib.Algebra.LeavittPathAlgebra.Basic.Paths
import Mathlib.Algebra.DirectSum.Internal

/-!
# Path Basis, Matrix Isomorphism, Laurent Quotient, and Shift Representation

This module constructs the Laurent quotient homomorphism `laurentHom K` (`ρ`), the row- and
column-finite shift representation `shiftRep K` (`Φ`), proves linear independence and spanning of
both the path basis `pathBasis K` and unital path basis `unitalPathBasis K`, establishes the
4-way direct sum decomposition `T_K = K1 ⊕ (⨁ e^n) ⊕ (⨁ (e^*)^n) ⊕ F`, realizes the
non-unital algebra isomorphism `FNonUnitalAlgEquiv K : F ≃ₙₐ[K] FinSuppMatrix ℕ K`, proves the
injectivity of `shiftRep K`, and establishes `ker (laurentHom K) = FIdeal K` and the quotient
isomorphism `ToeplitzAlgebra K ⧸ (FIdeal K).asIdeal ≃ₐ[K] K[T;T⁻¹]`.

## Main declarations

* `laurentHom`, `laurentHom_surjective`, `ker_laurentHom_eq_FIdeal`, `quotientEquivLaurent`:
  the Laurent quotient homomorphism `ρ` (`lem:quotient`).
* `shiftRep`, `shiftRep_injective`: the faithful shift representation `Φ` into `RcfMatrix ℕ K`.
* `pathBasis`, `unitalPathBasis`, `ToeplitzSummand`, `toeplitzSummand`,
  `isInternal_toeplitzSummand`: the path basis `B` and 4-way decomposition (`lem:path-basis`).
* `FBasis`, `FNonUnitalAlgEquiv`: the matrix-unit basis of `F` and `F ≃ₙₐ[K] FinSuppMatrix ℕ K`
  (`lem:matrix-units`).

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Sections 3 and 5:
* `lem:matrix-units` (L136-138) — `FBasis`, `FNonUnitalAlgEquiv`.
* `lem:path-basis` (L146-155) — `pathBasis`, `unitalPathBasis`, `isInternal_toeplitzSummand`.
* `lem:quotient` (L163-165) — `laurentHom`, `ker_laurentHom_eq_FIdeal`, `quotientEquivLaurent`.
* Faithful representation `Φ` (Section 5, L737-766) — `shiftRep`, `shiftRep_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open TauCeti TauCeti.LeavittPathAlgebra LaurentPolynomial

universe u

/-! ### 1. Laurent quotient homomorphism `ρ` and RCF shift representation `Φ` -/

section Homomorphisms

variable (K : Type u) [CommRing K]

/-- The Laurent polynomial quotient homomorphism `ρ : ToeplitzAlgebra K →ₐ[K] K[T;T⁻¹]`
sending `v ↦ 1`, `e ↦ T`, `e^* ↦ T⁻¹`, and `w, f, f^* ↦ 0` (`lem:quotient`). -/
noncomputable def laurentHom : ToeplitzAlgebra K →ₐ[K] K[T;T⁻¹] :=
  TauCeti.LeavittPathAlgebra.lift K <| mkToeplitzCKFamily (1 : K[T;T⁻¹]) 0 (T 1) (T (-1)) 0 0
    (add_zero 1) (one_mul 1) (zero_mul 0) (mul_zero 1) (zero_mul 1)
    (one_mul _) (mul_one _) (one_mul _) (mul_one _)
    (mul_zero _) (mul_zero _) (zero_mul _) (zero_mul _)
    (by rw [← T_add, neg_add_cancel, T_zero]) (mul_zero _) (mul_zero _) (zero_mul _)
    (by rw [← T_add, add_neg_cancel, T_zero, mul_zero, add_zero])

@[simp] theorem laurentHom_vIdem : laurentHom K (vIdem K) = 1 := by
  rw [vIdem_def, laurentHom, lift_vertex, mkToeplitzCKFamily_vertex_v]
@[simp] theorem laurentHom_wIdem : laurentHom K (wIdem K) = 0 := by
  rw [wIdem_def, laurentHom, lift_vertex, mkToeplitzCKFamily_vertex_w]
@[simp] theorem laurentHom_eGen : laurentHom K (eGen K) = T 1 := by
  rw [eGen_def, laurentHom, lift_ghostArrow, mkToeplitzCKFamily_ghostArrow_loop]
@[simp] theorem laurentHom_eStar : laurentHom K (eStar K) = T (-1) := by
  rw [eStar_def, laurentHom, lift_realArrow, mkToeplitzCKFamily_realArrow_loop]
@[simp] theorem laurentHom_fGen : laurentHom K (fGen K) = 0 := by
  rw [fGen_def, laurentHom, lift_ghostArrow, mkToeplitzCKFamily_ghostArrow_sink]
@[simp] theorem laurentHom_fStar : laurentHom K (fStar K) = 0 := by
  rw [fStar_def, laurentHom, lift_realArrow, mkToeplitzCKFamily_realArrow_sink]
@[simp] theorem laurentHom_XGen : laurentHom K (XGen K) = T (-1) := by
  rw [XGen_def, map_add, laurentHom_eStar, laurentHom_fStar, add_zero]
@[simp] theorem laurentHom_YGen : laurentHom K (YGen K) = T 1 := by
  rw [YGen_def, map_add, laurentHom_eGen, laurentHom_fGen, add_zero]

@[simp] theorem laurentHom_eGen_pow (n : ℕ) : laurentHom K (eGen K ^ n) = T (n : ℤ) := by
  rw [map_pow, laurentHom_eGen, T_pow, mul_one]

@[simp] theorem laurentHom_eStar_pow (n : ℕ) : laurentHom K (eStar K ^ n) = T (-(n : ℤ)) := by
  rw [map_pow, laurentHom_eStar, T_pow, mul_neg, mul_one]

@[simp] theorem laurentHom_FMat (i j : ℕ) : laurentHom K (FMat K i j) = 0 := by
  rw [FMat_def, ← αPath_mul_wIdem K i, map_mul, map_mul, laurentHom_wIdem, mul_zero, zero_mul]

theorem laurentHom_eq_zero_of_mem_FSubmodule {x : ToeplitzAlgebra K} (hx : x ∈ FSubmodule K) :
    laurentHom K x = 0 := by
  rw [FSubmodule_def] at hx
  refine Submodule.span_induction ?_ (map_zero _)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
  rintro _ ⟨⟨i, j⟩, rfl⟩; exact laurentHom_FMat K i j

theorem laurentHom_surjective : Function.Surjective (laurentHom K) := by
  intro p
  induction p using LaurentPolynomial.induction_on with
  | h_C a =>
    refine ⟨a • 1, ?_⟩
    rw [map_smul, map_one, Algebra.smul_def, mul_one, LaurentPolynomial.C_eq_algebraMap]
  | h_add hp hq =>
    obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | h_C_mul_T n a _ =>
    refine ⟨a • eGen K ^ (n + 1), ?_⟩
    rw [map_smul, laurentHom_eGen_pow, Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap,
      Nat.cast_add, Nat.cast_one]
  | h_C_mul_T_Z n a _ =>
    refine ⟨a • eStar K ^ (n + 1), ?_⟩
    rw [map_smul, laurentHom_eStar_pow, Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap,
      Nat.cast_add, Nat.cast_one]
    congr 2; ring

/-- Partial bijection `k ↦ k + 1` from `{k | 1 ≤ k}` onto `{k | 2 ≤ k}` for the shift
representation `Φ`. -/
def succFrom1 : PartialEquiv ℕ ℕ where
  toFun k := k + 1
  invFun k := k - 1
  source := {k | 1 ≤ k}
  target := {k | 2 ≤ k}
  map_source' k hk := by dsimp at hk ⊢; omega
  map_target' k hk := by dsimp at hk ⊢; omega
  left_inv' k _ := by dsimp
  right_inv' k hk := by dsimp at hk ⊢; omega

@[simp] theorem succFrom1_source (k : ℕ) : k ∈ succFrom1.source ↔ 1 ≤ k := by
  rw [succFrom1]; simp

@[simp] theorem succFrom1_target (k : ℕ) : k ∈ succFrom1.target ↔ 2 ≤ k := by
  rw [succFrom1]; simp

@[simp] theorem succFrom1_apply (k : ℕ) : succFrom1 k = k + 1 := by
  dsimp [succFrom1]

@[simp] theorem succFrom1_symm_apply (k : ℕ) : succFrom1.symm k = k - 1 := by
  dsimp [succFrom1]

private theorem diagProjSet_one_mul_partialPerm_symm :
    Matrix.RcfMatrix.diagProjSet (A := K) {k : ℕ | 1 ≤ k} *
        Matrix.RcfMatrix.partialPerm succFrom1.symm =
      Matrix.RcfMatrix.partialPerm succFrom1.symm := by
  classical
  ext i j
  rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzi
    exact hz (by simp [Matrix.RcfMatrix.entry_diagProjSet, Ne.symm hzi])]
  rw [Finset.sum_singleton, Matrix.RcfMatrix.entry_diagProjSet, Matrix.RcfMatrix.entry_partialPerm]
  simp only [Set.mem_ofPred_eq, true_and, PartialEquiv.symm_source, succFrom1_target,
    succFrom1_symm_apply]
  split_ifs <;> simp_all

private theorem partialPerm_symm_mul_diagProjSet_one :
    Matrix.RcfMatrix.partialPerm (A := K) succFrom1.symm *
        Matrix.RcfMatrix.diagProjSet {k : ℕ | 1 ≤ k} =
      Matrix.RcfMatrix.partialPerm succFrom1.symm := by
  classical
  ext i j
  rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {j}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzj
    exact hz (by simp [Matrix.RcfMatrix.entry_diagProjSet, hzj])]
  rw [Finset.sum_singleton, Matrix.RcfMatrix.entry_diagProjSet, Matrix.RcfMatrix.entry_partialPerm]
  simp only [Set.mem_ofPred_eq, true_and, PartialEquiv.symm_source, succFrom1_target,
    succFrom1_symm_apply]
  split_ifs <;> simp_all; omega

private theorem diagProjSet_one_mul_partialPerm :
    Matrix.RcfMatrix.diagProjSet (A := K) {k : ℕ | 1 ≤ k} *
        Matrix.RcfMatrix.partialPerm succFrom1 =
      Matrix.RcfMatrix.partialPerm succFrom1 := by
  classical
  ext i j
  rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzi
    exact hz (by simp [Matrix.RcfMatrix.entry_diagProjSet, Ne.symm hzi])]
  rw [Finset.sum_singleton, Matrix.RcfMatrix.entry_diagProjSet, Matrix.RcfMatrix.entry_partialPerm]
  simp only [Set.mem_ofPred_eq, true_and, succFrom1_source, succFrom1_apply]
  split_ifs <;> simp_all

private theorem partialPerm_mul_diagProjSet_one :
    Matrix.RcfMatrix.partialPerm (A := K) succFrom1 *
        Matrix.RcfMatrix.diagProjSet {k : ℕ | 1 ≤ k} =
      Matrix.RcfMatrix.partialPerm succFrom1 := by
  classical
  ext i j
  rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {j}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzj
    exact hz (by simp [Matrix.RcfMatrix.entry_diagProjSet, hzj])]
  rw [Finset.sum_singleton, Matrix.RcfMatrix.entry_diagProjSet, Matrix.RcfMatrix.entry_partialPerm]
  simp only [Set.mem_ofPred_eq, true_and, succFrom1_source, succFrom1_apply]
  split_ifs <;> simp_all

private theorem partialPerm_mul_symm_succFrom1 :
    Matrix.RcfMatrix.partialPerm (A := K) succFrom1 *
        Matrix.RcfMatrix.partialPerm succFrom1.symm =
      Matrix.RcfMatrix.diagProjSet {k : ℕ | 1 ≤ k} := by
  rw [Matrix.RcfMatrix.partialPerm_mul_symm]
  congr 1

/-- The shift representation `Φ : ToeplitzAlgebra K →ₐ[K] Matrix.RcfMatrix ℕ K`, realizing
`FMat K i j ↦ E_{ij}`, `YGen K ↦ ∑ E_{i+1,i}`, `XGen K ↦ ∑ E_{i,i+1}`. -/
noncomputable def shiftRep : ToeplitzAlgebra K →ₐ[K] Matrix.RcfMatrix ℕ K :=
  TauCeti.LeavittPathAlgebra.lift K <|
    mkToeplitzCKFamily
      (Matrix.RcfMatrix.diagProjSet {k : ℕ | 1 ≤ k})
      (Matrix.RcfMatrix.single 0 0 (1 : K))
      (Matrix.RcfMatrix.partialPerm succFrom1.symm)
      (Matrix.RcfMatrix.partialPerm succFrom1)
      (Matrix.RcfMatrix.single 1 0 (1 : K))
      (Matrix.RcfMatrix.single 0 1 (1 : K))
      (by
        classical
        ext i j
        rw [Matrix.RcfMatrix.entry_add, Matrix.RcfMatrix.entry_diagProjSet,
          Matrix.RcfMatrix.entry_single, Matrix.RcfMatrix.entry_one]
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> simp_all <;> omega)
      (Matrix.RcfMatrix.diagProjSet_mul_self _)
      (by simp)
      (by
        classical
        rw [Matrix.RcfMatrix.diagProjSet_mul_single]
        simp [Set.mem_ofPred_eq])
      (by
        classical
        rw [Matrix.RcfMatrix.single_mul_diagProjSet]
        simp [Set.mem_ofPred_eq])
      (diagProjSet_one_mul_partialPerm_symm K)
      (partialPerm_symm_mul_diagProjSet_one K)
      (diagProjSet_one_mul_partialPerm K)
      (partialPerm_mul_diagProjSet_one K)
      (by
        classical
        rw [Matrix.RcfMatrix.diagProjSet_mul_single]
        simp [Set.mem_ofPred_eq])
      (by simp)
      (by simp)
      (by
        classical
        rw [Matrix.RcfMatrix.single_mul_diagProjSet]
        simp [Set.mem_ofPred_eq])
      (partialPerm_mul_symm_succFrom1 K)
      (by simp)
      (by
        classical
        rw [Matrix.RcfMatrix.partialPerm_mul_single]
        simp)
      (by
        classical
        rw [Matrix.RcfMatrix.single_mul_partialPerm]
        simp)
      (by
        classical
        rw [Matrix.RcfMatrix.symm_mul_partialPerm]
        ext i j
        rw [Matrix.RcfMatrix.entry_add, Matrix.RcfMatrix.entry_diagProjSet,
          Matrix.RcfMatrix.entry_diagProjSet, Matrix.RcfMatrix.single_mul_single_same, mul_one,
          Matrix.RcfMatrix.entry_single]
        simp only [Set.mem_ofPred_eq, succFrom1_target]
        split_ifs <;> simp_all <;> omega)

@[simp] theorem shiftRep_vIdem :
    shiftRep K (vIdem K) = Matrix.RcfMatrix.diagProjSet {k : ℕ | 1 ≤ k} := by
  rw [vIdem_def, shiftRep, lift_vertex, mkToeplitzCKFamily_vertex_v]
@[simp] theorem shiftRep_wIdem : shiftRep K (wIdem K) = Matrix.RcfMatrix.single 0 0 1 := by
  rw [wIdem_def, shiftRep, lift_vertex, mkToeplitzCKFamily_vertex_w]
@[simp] theorem shiftRep_eGen :
    shiftRep K (eGen K) = Matrix.RcfMatrix.partialPerm succFrom1.symm := by
  rw [eGen_def, shiftRep, lift_ghostArrow, mkToeplitzCKFamily_ghostArrow_loop]
@[simp] theorem shiftRep_eStar :
    shiftRep K (eStar K) = Matrix.RcfMatrix.partialPerm succFrom1 := by
  rw [eStar_def, shiftRep, lift_realArrow, mkToeplitzCKFamily_realArrow_loop]
@[simp] theorem shiftRep_fGen : shiftRep K (fGen K) = Matrix.RcfMatrix.single 1 0 1 := by
  rw [fGen_def, shiftRep, lift_ghostArrow, mkToeplitzCKFamily_ghostArrow_sink]
@[simp] theorem shiftRep_fStar : shiftRep K (fStar K) = Matrix.RcfMatrix.single 0 1 1 := by
  rw [fStar_def, shiftRep, lift_realArrow, mkToeplitzCKFamily_realArrow_sink]

@[simp] theorem shiftRep_αPath (i : ℕ) :
    shiftRep K (αPath K i) = Matrix.RcfMatrix.single i 0 1 := by
  induction i with
  | zero => simp [αPath_zero]
  | succ k ih =>
    cases k with
    | zero => simp [αPath_succ]
    | succ m =>
      classical
      rw [← eGen_mul_αPath_succ, map_mul, ih, shiftRep_eGen,
        Matrix.RcfMatrix.partialPerm_mul_single]
      simp

@[simp] theorem shiftRep_αStarPath (j : ℕ) :
    shiftRep K (αStarPath K j) = Matrix.RcfMatrix.single 0 j 1 := by
  induction j with
  | zero => simp [αStarPath_zero]
  | succ k ih =>
    cases k with
    | zero => simp [αStarPath_succ]
    | succ m =>
      classical
      rw [← αStarPath_succ_mul_eStar, map_mul, ih, shiftRep_eStar,
        Matrix.RcfMatrix.single_mul_partialPerm]
      simp

@[simp] theorem shiftRep_FMat (i j : ℕ) :
    shiftRep K (FMat K i j) = Matrix.RcfMatrix.single i j 1 := by
  rw [FMat_def, map_mul, shiftRep_αPath, shiftRep_αStarPath,
    Matrix.RcfMatrix.single_mul_single_same, mul_one]

theorem shiftRep_YGen_entry (i j : ℕ) :
    (shiftRep K (YGen K)).entry i j = if i = j + 1 then 1 else 0 := by
  classical
  rw [YGen_def, map_add, Matrix.RcfMatrix.entry_add, shiftRep_eGen, shiftRep_fGen,
    Matrix.RcfMatrix.entry_partialPerm, Matrix.RcfMatrix.entry_single]
  simp only [PartialEquiv.symm_source, succFrom1_target, succFrom1_symm_apply]
  by_cases hj : j = 0
  · subst hj
    have h1 : ¬(2 ≤ i ∧ i - 1 = 0) := by omega
    by_cases hi1 : i = 1
    · subst hi1; simp
    · have h2 : 1 ≠ i := Ne.symm hi1
      have h3 : i ≠ 0 + 1 := by omega
      simp [h1, h2, h3]
  · have hno : ¬(1 = i ∧ 0 = j) := fun h ↦ hj h.2.symm
    simp only [hno, ↓reduceIte, add_zero]
    by_cases hi : i = j + 1 <;> simp [hi] <;> omega

theorem shiftRep_XGen_entry (i j : ℕ) :
    (shiftRep K (XGen K)).entry i j = if j = i + 1 then 1 else 0 := by
  classical
  rw [XGen_def, map_add, Matrix.RcfMatrix.entry_add, shiftRep_eStar, shiftRep_fStar,
    Matrix.RcfMatrix.entry_partialPerm, Matrix.RcfMatrix.entry_single]
  simp only [succFrom1_source, succFrom1_apply]
  by_cases hi : i = 0
  · subst hi; by_cases hj : j = 1 <;> simp [hj]; omega
  · have hno : ¬(0 = i ∧ 1 = j) := fun h ↦ hi h.1.symm
    simp only [hno, ↓reduceIte, add_zero]
    by_cases hj : j = i + 1 <;> simp [hj] <;> omega

theorem shiftRep_eGen_pow_entry (m : ℕ) (hm : 0 < m) (i j : ℕ) :
    (shiftRep K (eGen K ^ m)).entry i j = if 1 ≤ j ∧ i = j + m then 1 else 0 := by
  induction m generalizing i j with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k ih =>
    cases k with
    | zero =>
      classical
      simp only [Nat.zero_add, pow_one, shiftRep_eGen, Matrix.RcfMatrix.entry_partialPerm,
        PartialEquiv.symm_source, succFrom1_target, succFrom1_symm_apply]
      by_cases hj : 1 ≤ j <;> by_cases hi : i = j + 1 <;> simp [hj, hi] <;> omega
    | succ k =>
      classical
      rw [pow_succ', map_mul, Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i - 1}) fun z hz ↦
        by
        rw [Finset.mem_singleton]; by_contra hzi
        have : (shiftRep K (eGen K)).entry i z = 0 := by
          rw [shiftRep_eGen, Matrix.RcfMatrix.entry_partialPerm]
          simp only [PartialEquiv.symm_source, succFrom1_target, succFrom1_symm_apply]
          split_ifs with h
          · exfalso; apply hzi; omega
          · rfl
        exact hz (by rw [this, zero_mul])]
      rw [Finset.sum_singleton, ih (Nat.succ_pos k), shiftRep_eGen,
        Matrix.RcfMatrix.entry_partialPerm]
      simp only [PartialEquiv.symm_source, succFrom1_target, succFrom1_symm_apply]
      split_ifs <;> simp_all <;> omega

theorem shiftRep_eStar_pow_entry (n : ℕ) (hn : 0 < n) (i j : ℕ) :
    (shiftRep K (eStar K ^ n)).entry i j = if n + 1 ≤ j ∧ i + n = j then 1 else 0 := by
  induction n generalizing i j with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k ih =>
    cases k with
    | zero =>
      classical
      simp only [Nat.zero_add, pow_one, shiftRep_eStar, Matrix.RcfMatrix.entry_partialPerm,
        succFrom1_source, succFrom1_apply]
      by_cases hj : 2 ≤ j <;> by_cases hi : i + 1 = j <;> simp [hj, hi] <;> omega
    | succ k =>
      classical
      rw [pow_succ', map_mul, Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i + 1}) fun z hz ↦
        by
        rw [Finset.mem_singleton]; by_contra hzi
        have : (shiftRep K (eStar K)).entry i z = 0 := by
          rw [shiftRep_eStar, Matrix.RcfMatrix.entry_partialPerm]
          simp only [succFrom1_source, succFrom1_apply]
          split_ifs with h
          · exact False.elim (hzi h.2.symm)
          · rfl
        exact hz (by rw [this, zero_mul])]
      rw [Finset.sum_singleton, ih (Nat.succ_pos k), shiftRep_eStar,
        Matrix.RcfMatrix.entry_partialPerm]
      simp only [succFrom1_source, succFrom1_apply]
      split_ifs <;> simp_all <;> omega

end Homomorphisms

/-! ### 2. Path basis (`lem:path-basis`), 4-way decomposition, `F ≃ₙₐ[K] M_∞(K)`, and quotient -/

section PathBasisAndQuotient

variable (K : Type u) [CommRing K]

/-- Indexing function for the path basis `B` of `ToeplitzAlgebra K` (`lem:path-basis`):
`Sum.inl 0 ↦ v`, `Sum.inl (m + 1) ↦ e^(m + 1)`, `Sum.inl (-(n + 1)) ↦ (e^*)^(n + 1)`,
`Sum.inr (i, j) ↦ F_{ij}`. -/
noncomputable def pathBasisElem : ℤ ⊕ ℕ × ℕ → ToeplitzAlgebra K
  | .inl 0 => vIdem K
  | .inl (Int.ofNat (m + 1)) => eGen K ^ (m + 1)
  | .inl (Int.negSucc n) => eStar K ^ (n + 1)
  | .inr (i, j) => FMat K i j

@[simp] theorem pathBasisElem_inl_zero : pathBasisElem K (.inl 0) = vIdem K := by
  rw [pathBasisElem]
theorem pathBasisElem_inl_succ (m : ℕ) :
    pathBasisElem K (.inl ((m + 1 : ℕ) : ℤ)) = eGen K ^ (m + 1) := by
  rw [← Int.ofNat_eq_natCast, pathBasisElem]
@[simp] theorem pathBasisElem_inl_negSucc (n : ℕ) :
    pathBasisElem K (.inl (Int.negSucc n)) = eStar K ^ (n + 1) := by
  rw [pathBasisElem]
@[simp] theorem pathBasisElem_inr (p : ℕ × ℕ) :
    pathBasisElem K (.inr p) = FMat K p.1 p.2 := by
  rw [pathBasisElem]

@[simp] theorem laurentHom_pathBasisElem_inl (k : ℤ) :
    laurentHom K (pathBasisElem K (.inl k)) = T k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Int.ofNat_eq_natCast, pathBasisElem_inl_succ, laurentHom_eGen_pow]
  | negSucc n =>
    rw [pathBasisElem_inl_negSucc, laurentHom_eStar_pow, Int.negSucc_eq,
      Nat.cast_add, Nat.cast_one]

theorem laurentHom_pathBasisElem_inr (p : ℕ × ℕ) :
    laurentHom K (pathBasisElem K (.inr p)) = 0 :=
  laurentHom_FMat K p.1 p.2

/-- Linear independence of `pathBasisElem K` via `laurentHom` and `shiftRep`. -/
theorem linearIndependent_pathBasisElem : LinearIndependent K (pathBasisElem K) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hrho := congrArg (laurentHom K) hc
  rw [map_sum, map_zero] at hrho
  have hinl : ∀ k : ℤ, Sum.inl k ∈ s → c (.inl k) = 0 := by
    intro k hks
    have hcoeff := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff k) hrho
    rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum] at hcoeff
    change (Finsupp.applyAddHom k)
        (∑ x ∈ s, (laurentHom K (c x • pathBasisElem K x)).coeff) =
      (Finsupp.applyAddHom k) 0 at hcoeff
    rw [map_sum, map_zero] at hcoeff
    simp only [Finsupp.applyAddHom_apply] at hcoeff
    have hterm : ∀ x ∈ s, (laurentHom K (c x • pathBasisElem K x)).coeff k =
        if x = .inl k then c (.inl k) else 0 := by
      intro x _
      rcases x with m | p
      · rw [map_smul, laurentHom_pathBasisElem_inl, smul_eq_C_mul, ← single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk]
      · rw [map_smul, laurentHom_pathBasisElem_inr, smul_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply]
        simp only [reduceCtorEq, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
    simp only [hks, ↓reduceIte] at hcoeff
    exact hcoeff
  have hcF : (∑ x ∈ s.filter (fun x ↦ x.isRight), c x • pathBasisElem K x) = 0 := by
    rw [← hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases x with k | p
    · simp [hinl k hx]
    · simp
  have hshift := congrArg (shiftRep K) hcF
  rw [map_sum, map_zero] at hshift
  rcases i with k | ⟨a, b⟩
  · exact hinl k hi
  · have hent := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry a b) hshift
    rw [Matrix.RcfMatrix.entry_zero, Matrix.RcfMatrix.entry_sum] at hent
    have hterm : ∀ x ∈ s.filter (fun x ↦ x.isRight),
        (shiftRep K (c x • pathBasisElem K x)).entry a b =
          if x = .inr (a, b) then c (.inr (a, b)) else 0 := by
      classical
      intro x hx
      rcases x with k | ⟨p, q⟩
      · simp [Finset.mem_filter] at hx
      · rw [pathBasisElem_inr, map_smul, shiftRep_FMat, Matrix.RcfMatrix.entry_smul,
          Matrix.RcfMatrix.entry_single, smul_eq_mul]
        by_cases hpq : (p, q) = (a, b)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq; simp
        · have hne : ¬(p = a ∧ q = b) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
          simp [hne, hpq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hent
    simpa [Finset.mem_filter, hi] using hent

private theorem fStar_mul_eStar_pow_vIdem (k : ℕ) :
    fStar K * eStar K ^ k * vIdem K = fStar K * eStar K ^ k := by
  cases k with
  | zero => simp
  | succ m => rw [pow_succ, mul_assoc (fStar K), mul_assoc, eStar_mul_vIdem, ← mul_assoc]

private theorem path_classification {u w' : ToeplitzVertex} (p : Quiver.Path u w') :
    (w' = .v → u = .v ∧ ghostPath K p = vIdem K * eGen K ^ p.length ∧
      realPath K p = eStar K ^ p.length * vIdem K) ∧
    (w' = .w → ghostPath K p = αPath K p.length ∧ realPath K p = αStarPath K p.length) := by
  induction p with
  | nil =>
    cases u
    · exact ⟨fun _ ↦ ⟨rfl, by simp [vIdem_def], by simp [vIdem_def]⟩, nofun⟩
    · exact ⟨nofun, fun _ ↦
        ⟨by simp [ghostPath_nil, ← wIdem_def, αPath_zero],
         by simp [realPath_nil, ← wIdem_def, αStarPath_zero]⟩⟩
  | cons p a ih =>
    cases a with
    | loop =>
      obtain ⟨rfl, hg, hr⟩ := ih.1 rfl
      refine ⟨fun _ ↦ ⟨rfl, ?_, ?_⟩, nofun⟩
      · rw [ghostPath_cons, hg, Quiver.Path.length_cons, pow_succ,
          show ghostArrow K ToeplitzArrow.loop = eGen K from (eGen_def K).symm, mul_assoc]
      · rw [realPath_cons, hr, Quiver.Path.length_cons, pow_succ',
          show realArrow K ToeplitzArrow.loop = eStar K from (eStar_def K).symm, mul_assoc]
    | sink =>
      obtain ⟨rfl, hg, hr⟩ := ih.1 rfl
      refine ⟨nofun, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [ghostPath_cons, hg, Quiver.Path.length_cons, αPath_succ,
          show ghostArrow K ToeplitzArrow.sink = fGen K from (fGen_def K).symm,
          ← eGen_pow_mul_vIdem, mul_assoc, vIdem_mul_fGen]
      · rw [realPath_cons, hr, Quiver.Path.length_cons, αStarPath_succ,
          show realArrow K ToeplitzArrow.sink = fStar K from (fStar_def K).symm,
          ← mul_assoc, fStar_mul_eStar_pow_vIdem K]

private theorem vIdem_mul_eGen_pow {m : ℕ} (hm : 0 < m) :
    vIdem K * eGen K ^ m = eGen K ^ m := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m' => rw [pow_succ', ← mul_assoc, vIdem_mul_eGen]

private theorem eGen_pow_mul_vIdem_of_pos {m : ℕ} (hm : 0 < m) :
    eGen K ^ m * vIdem K = eGen K ^ m := by
  rw [eGen_pow_mul_vIdem, vIdem_mul_eGen_pow K hm]

private theorem vIdem_mul_eStar_pow {n : ℕ} (hn : 0 < n) :
    vIdem K * eStar K ^ n = eStar K ^ n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n' => rw [pow_succ', ← mul_assoc, vIdem_mul_eStar]

private theorem eStar_pow_mul_vIdem_of_pos {n : ℕ} (hn : 0 < n) :
    eStar K ^ n * vIdem K = eStar K ^ n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n' => rw [pow_succ, mul_assoc, eStar_mul_vIdem]

private theorem vIdem_mul_FMat_one_one : vIdem K * FMat K 1 1 = FMat K 1 1 := by
  rw [FMat_one_one, ← mul_assoc, vIdem_mul_fGen]

private theorem FMat_one_one_mul_vIdem : FMat K 1 1 * vIdem K = FMat K 1 1 := by
  rw [FMat_one_one, mul_assoc, fStar_mul_vIdem]

private theorem eGen_pow_mul_fGen_mul_fStar_mul_eStar_pow (m n : ℕ) :
    eGen K ^ m * (vIdem K - FMat K 1 1) * eStar K ^ n =
      eGen K ^ m * vIdem K * eStar K ^ n - FMat K (m + 1) (n + 1) := by
  have h1 : eGen K ^ m * FMat K 1 1 * eStar K ^ n = FMat K (m + 1) (n + 1) := by
    rw [FMat_one_one, FMat_succ_succ]
  rw [mul_sub, sub_mul, h1]

private theorem eGen_pow_vIdem_eStar_pow_mem_span (m n : ℕ) :
    vIdem K * eGen K ^ m * (eStar K ^ n * vIdem K) ∈
      Submodule.span K (Set.range (pathBasisElem K)) := by
  have hred : ∀ (k : ℕ) (a b : ℕ), min a b = k →
      vIdem K * eGen K ^ a * (eStar K ^ b * vIdem K) ∈
        Submodule.span K (Set.range (pathBasisElem K)) := by
    intro k
    induction k with
    | zero =>
      intro a b hmin
      rcases Nat.min_eq_zero_iff.mp hmin with rfl | rfl
      · cases b with
        | zero =>
          simp only [pow_zero, mul_one, one_mul, vIdem_mul_self]
          exact Submodule.subset_span ⟨.inl 0, pathBasisElem_inl_zero K⟩
        | succ n =>
          rw [pow_zero, mul_one, eStar_pow_mul_vIdem_of_pos K (Nat.succ_pos n),
            vIdem_mul_eStar_pow K (Nat.succ_pos n)]
          exact Submodule.subset_span ⟨.inl (Int.negSucc n), pathBasisElem_inl_negSucc K n⟩
      · cases a with
        | zero =>
          simp only [pow_zero, mul_one, one_mul, vIdem_mul_self]
          exact Submodule.subset_span ⟨.inl 0, pathBasisElem_inl_zero K⟩
        | succ m =>
          rw [pow_zero, one_mul, vIdem_mul_eGen_pow K (Nat.succ_pos m),
            eGen_pow_mul_vIdem_of_pos K (Nat.succ_pos m)]
          exact Submodule.subset_span ⟨.inl ((m + 1 : ℕ) : ℤ), pathBasisElem_inl_succ K m⟩
    | succ k ih =>
      intro a b hmin
      cases a with
      | zero => simp at hmin
      | succ m =>
        cases b with
        | zero => simp at hmin
        | succ n =>
          have hmin' : min m n = k := by omega
          have hmid : eGen K ^ (m + 1) * eStar K ^ (n + 1) =
              eGen K ^ m * vIdem K * eStar K ^ n - FMat K (m + 1) (n + 1) := by
            rw [pow_succ, pow_succ', mul_assoc (eGen K ^ m), ← mul_assoc (eGen K),
              eGen_mul_eStar_eq, ← FMat_one_one, ← mul_assoc,
              eGen_pow_mul_fGen_mul_fStar_mul_eStar_pow]
          have hvmid : vIdem K * (eGen K ^ m * vIdem K * eStar K ^ n) * vIdem K =
              vIdem K * eGen K ^ m * (eStar K ^ n * vIdem K) := by
            rw [eGen_pow_mul_vIdem, ← mul_assoc (vIdem K), ← mul_assoc (vIdem K),
              vIdem_mul_self, mul_assoc, mul_assoc]
          have hF1 : vIdem K * FMat K (m + 1) (n + 1) = FMat K (m + 1) (n + 1) := by
            rw [FMat_succ_succ, ← FMat_one_one, ← mul_assoc, ← mul_assoc]
            cases m with
            | zero => simp only [pow_zero, mul_one, one_mul, vIdem_mul_FMat_one_one]
            | succ m' => rw [vIdem_mul_eGen_pow K (Nat.succ_pos m')]
          have hF2 : FMat K (m + 1) (n + 1) * vIdem K = FMat K (m + 1) (n + 1) := by
            rw [FMat_succ_succ, ← FMat_one_one, mul_assoc, mul_assoc (eGen K ^ m)]
            cases n with
            | zero => rw [pow_zero, one_mul, mul_one, FMat_one_one_mul_vIdem]
            | succ n' =>
              rw [eStar_pow_mul_vIdem_of_pos K (Nat.succ_pos n'), Nat.succ_eq_add_one, mul_assoc]
          have hstep : vIdem K * eGen K ^ (m + 1) * (eStar K ^ (n + 1) * vIdem K) =
              vIdem K * eGen K ^ m * (eStar K ^ n * vIdem K) - FMat K (m + 1) (n + 1) := by
            calc
              vIdem K * eGen K ^ (m + 1) * (eStar K ^ (n + 1) * vIdem K)
                  = vIdem K * (eGen K ^ (m + 1) * eStar K ^ (n + 1)) * vIdem K := by
                      simp only [mul_assoc]
              _ = vIdem K * (eGen K ^ m * vIdem K * eStar K ^ n - FMat K (m + 1) (n + 1)) *
                    vIdem K := by rw [hmid]
              _ = vIdem K * (eGen K ^ m * vIdem K * eStar K ^ n) * vIdem K -
                    vIdem K * FMat K (m + 1) (n + 1) * vIdem K := by rw [mul_sub, sub_mul]
              _ = vIdem K * eGen K ^ m * (eStar K ^ n * vIdem K) - FMat K (m + 1) (n + 1) := by
                    rw [hvmid, hF1, hF2]
          rw [hstep]
          exact Submodule.sub_mem _ (ih m n hmin')
            (Submodule.subset_span ⟨.inr (m + 1, n + 1), pathBasisElem_inr K (m + 1, n + 1)⟩)
  exact hred (min m n) m n rfl

/-- `pathBasisElem K` spans `ToeplitzAlgebra K`. -/
theorem span_pathBasisElem_eq_top :
    Submodule.span K (Set.range (pathBasisElem K)) = ⊤ := by
  rw [eq_top_iff, ← span_ghostMonomialSet K ToeplitzVertex]
  refine Submodule.span_le.mpr ?_
  intro z hz
  obtain ⟨u, u', w', μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff K ToeplitzVertex).mp hz
  cases w' with
  | v =>
    obtain ⟨rfl, hμ, _⟩ := (path_classification K μ).1 rfl
    obtain ⟨rfl, _, hν⟩ := (path_classification K ν).1 rfl
    rw [hμ, hν]
    exact eGen_pow_vIdem_eStar_pow_mem_span K μ.length ν.length
  | w =>
    obtain ⟨hμ, _⟩ := (path_classification K μ).2 rfl
    obtain ⟨_, hν⟩ := (path_classification K ν).2 rfl
    rw [hμ, hν, ← FMat_def]
    exact Submodule.subset_span ⟨.inr (μ.length, ν.length), pathBasisElem_inr K _⟩

/-- The canonical path `K`-basis `B` of `ToeplitzAlgebra K` (`lem:path-basis`). -/
noncomputable def pathBasis : Module.Basis (ℤ ⊕ ℕ × ℕ) K (ToeplitzAlgebra K) :=
  Module.Basis.mk (linearIndependent_pathBasisElem K) (span_pathBasisElem_eq_top K).ge

@[simp] theorem pathBasis_apply (x : ℤ ⊕ ℕ × ℕ) : pathBasis K x = pathBasisElem K x :=
  congrFun (Module.Basis.coe_mk _ _) x

/-- Unital variant of the path basis indexing function replacing `v` by `1 = v + w`. -/
noncomputable def unitalPathBasisElem : ℤ ⊕ ℕ × ℕ → ToeplitzAlgebra K
  | .inl 0 => 1
  | .inl (Int.ofNat (m + 1)) => eGen K ^ (m + 1)
  | .inl (Int.negSucc n) => eStar K ^ (n + 1)
  | .inr (i, j) => FMat K i j

@[simp] theorem unitalPathBasisElem_inl_zero : unitalPathBasisElem K (.inl 0) = 1 := by
  rw [unitalPathBasisElem]
theorem unitalPathBasisElem_inl_succ (m : ℕ) :
    unitalPathBasisElem K (.inl ((m + 1 : ℕ) : ℤ)) = eGen K ^ (m + 1) := by
  rw [← Int.ofNat_eq_natCast, unitalPathBasisElem]
@[simp] theorem unitalPathBasisElem_inl_negSucc (n : ℕ) :
    unitalPathBasisElem K (.inl (Int.negSucc n)) = eStar K ^ (n + 1) := by
  rw [unitalPathBasisElem]
@[simp] theorem unitalPathBasisElem_inr (p : ℕ × ℕ) :
    unitalPathBasisElem K (.inr p) = FMat K p.1 p.2 := by
  rw [unitalPathBasisElem]

@[simp] theorem laurentHom_unitalPathBasisElem_inl (k : ℤ) :
    laurentHom K (unitalPathBasisElem K (.inl k)) = T k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ, laurentHom_eGen_pow]
  | negSucc n =>
    rw [unitalPathBasisElem_inl_negSucc, laurentHom_eStar_pow, Int.negSucc_eq,
      Nat.cast_add, Nat.cast_one]

private theorem unitalPathBasisElem_eq_pathBasisElem_of_ne {x : ℤ ⊕ ℕ × ℕ}
    (hx : x ≠ .inl 0) : unitalPathBasisElem K x = pathBasisElem K x := by
  rcases x with k | p
  · cases k with
    | ofNat m =>
      cases m with
      | zero => exact (hx rfl).elim
      | succ m => rw [unitalPathBasisElem, pathBasisElem]
    | negSucc n => rw [unitalPathBasisElem, pathBasisElem]
  · rw [unitalPathBasisElem, pathBasisElem]

/-- Linear independence of `unitalPathBasisElem K`. -/
theorem linearIndependent_unitalPathBasisElem :
    LinearIndependent K (unitalPathBasisElem K) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let c₀ : ℤ ⊕ ℕ × ℕ → K := fun x ↦ if x ∈ s then c x else 0
  let c' : ℤ ⊕ ℕ × ℕ → K := fun x ↦
    if x = .inr (0, 0) then c₀ (.inr (0, 0)) + c₀ (.inl 0) else c₀ x
  let s' : Finset (ℤ ⊕ ℕ × ℕ) := insert (.inr (0, 0)) (insert (.inl 0) s)
  have hs_sub : s ⊆ s' := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hc₀_sum : ∑ x ∈ s', c₀ x • pathBasisElem K x = ∑ x ∈ s, c x • pathBasisElem K x := by
    rw [← Finset.sum_subset hs_sub (fun x _ hxs ↦ by simp [c₀, hxs])]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [c₀, hx]
  have hdiff : unitalPathBasisElem K (.inl 0) = vIdem K + FMat K 0 0 := by
    rw [unitalPathBasisElem_inl_zero, FMat_zero_zero, vIdem_add_wIdem]
  have hpb : ∑ x ∈ s, c x • unitalPathBasisElem K x =
      ∑ x ∈ s, c x • pathBasisElem K x + c₀ (.inl 0) • FMat K 0 0 := by
    have hsplit : ∑ x ∈ s, c x • unitalPathBasisElem K x =
        ∑ x ∈ s, (c x • pathBasisElem K x +
          if x = .inl 0 then c x • FMat K 0 0 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : x = .inl 0
      · subst hx0
        rw [hdiff, pathBasisElem_inl_zero, smul_add]
        simp only [↓reduceIte]
      · simp [hx0, unitalPathBasisElem_eq_pathBasisElem_of_ne K hx0]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    by_cases h0s : (.inl 0 : ℤ ⊕ ℕ × ℕ) ∈ s
    · rw [Finset.sum_eq_single (.inl 0) (fun x _ hne ↦ by simp [hne]) (fun h ↦ (h h0s).elim)]
      simp [c₀, h0s]
    · simp only [c₀, h0s, ↓reduceIte, zero_smul]
      exact Finset.sum_eq_zero fun x hx ↦ by simp [show x ≠ .inl 0 from fun h ↦ h0s (h ▸ hx)]
  have hc'_sum : ∑ x ∈ s', c' x • pathBasisElem K x =
      ∑ x ∈ s', c₀ x • pathBasisElem K x + c₀ (.inl 0) • FMat K 0 0 := by
    have hsplit : ∀ x ∈ s', c' x • pathBasisElem K x =
        c₀ x • pathBasisElem K x +
          if x = .inr (0, 0) then c₀ (.inl 0) • FMat K 0 0 else 0 := by
      intro x _
      by_cases hxr : x = .inr (0, 0)
      · subst hxr; simp [c', add_smul]
      · simp [c', hxr]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [s', Finset.mem_insert_self, ↓reduceIte]
  have hsum : ∑ x ∈ s', c' x • pathBasisElem K x = 0 := by
    rw [hc'_sum, hc₀_sum, ← hpb, hc]
  have hzero := (linearIndependent_iff'.mp (linearIndependent_pathBasisElem K)) s' c' hsum
  have hc₀_inl : c₀ (.inl 0) = 0 := by
    by_cases h0s : (.inl 0 : ℤ ⊕ ℕ × ℕ) ∈ s
    · have h0s' : (.inl 0 : ℤ ⊕ ℕ × ℕ) ∈ s' :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have := hzero (.inl 0) h0s'
      simpa [c', c₀, h0s] using this
    · simp [c₀, h0s]
  have his' : i ∈ s' := hs_sub hi
  have hci := hzero i his'
  by_cases hir : i = .inr (0, 0)
  · subst hir; simpa [c', c₀, hi, hc₀_inl] using hci
  · simpa [c', c₀, hir, hi] using hci

/-- `unitalPathBasisElem K` spans `ToeplitzAlgebra K`. -/
theorem span_unitalPathBasisElem_eq_top :
    Submodule.span K (Set.range (unitalPathBasisElem K)) = ⊤ := by
  rw [eq_top_iff, ← span_pathBasisElem_eq_top K, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  by_cases hx0 : x = .inl 0
  · subst hx0
    rw [pathBasisElem_inl_zero, show vIdem K = 1 - FMat K 0 0 from by
      rw [FMat_zero_zero]; exact eq_sub_of_add_eq (vIdem_add_wIdem K)]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨.inl 0, unitalPathBasisElem_inl_zero K⟩)
      (Submodule.subset_span ⟨.inr (0, 0), unitalPathBasisElem_inr K (0, 0)⟩)
  · rw [← unitalPathBasisElem_eq_pathBasisElem_of_ne K hx0]
    exact Submodule.subset_span ⟨x, rfl⟩

/-- The unital path `K`-basis `{1} ∪ {e^n} ∪ {(e^*)^n} ∪ {F_{ij}}` of `ToeplitzAlgebra K`. -/
noncomputable def unitalPathBasis : Module.Basis (ℤ ⊕ ℕ × ℕ) K (ToeplitzAlgebra K) :=
  Module.Basis.mk (linearIndependent_unitalPathBasisElem K)
    (span_unitalPathBasisElem_eq_top K).ge

@[simp] theorem unitalPathBasis_apply (x : ℤ ⊕ ℕ × ℕ) :
    unitalPathBasis K x = unitalPathBasisElem K x :=
  congrFun (Module.Basis.coe_mk _ _) x

/-- The four direct summands in the decomposition
`T_K = K1 ⊕ (⨁_{n≥1} K e^n) ⊕ (⨁_{n≥1} K (e^*)^n) ⊕ F` (`lem:path-basis`). -/
inductive ToeplitzSummand : Type
  | scalar : ToeplitzSummand
  | posLoop : ToeplitzSummand
  | negLoop : ToeplitzSummand
  | finitary : ToeplitzSummand
  deriving DecidableEq

/-- The `K`-submodule of `ToeplitzAlgebra K` corresponding to each of the four summands in
`lem:path-basis`. -/
noncomputable def toeplitzSummand : ToeplitzSummand → Submodule K (ToeplitzAlgebra K)
  | .scalar => Submodule.span K {(1 : ToeplitzAlgebra K)}
  | .posLoop => Submodule.span K (Set.range fun m : ℕ ↦ eGen K ^ (m + 1))
  | .negLoop => Submodule.span K (Set.range fun n : ℕ ↦ eStar K ^ (n + 1))
  | .finitary => FSubmodule K

theorem toeplitzSummand_scalar :
    toeplitzSummand K .scalar = Submodule.span K {(1 : ToeplitzAlgebra K)} := by
  rw [toeplitzSummand]
theorem toeplitzSummand_posLoop :
    toeplitzSummand K .posLoop = Submodule.span K (Set.range fun m : ℕ ↦ eGen K ^ (m + 1)) := by
  rw [toeplitzSummand]
theorem toeplitzSummand_negLoop :
    toeplitzSummand K .negLoop = Submodule.span K (Set.range fun n : ℕ ↦ eStar K ^ (n + 1)) := by
  rw [toeplitzSummand]
theorem toeplitzSummand_finitary : toeplitzSummand K .finitary = FSubmodule K := by
  rw [toeplitzSummand]

private def summandKind : ℤ ⊕ ℕ × ℕ → ToeplitzSummand
  | .inl 0 => .scalar
  | .inl (Int.ofNat (_ + 1)) => .posLoop
  | .inl (Int.negSucc _) => .negLoop
  | .inr _ => .finitary

private theorem unitalPathBasisElem_mem_toeplitzSummand (x : ℤ ⊕ ℕ × ℕ) :
    unitalPathBasisElem K x ∈ toeplitzSummand K (summandKind x) := by
  rcases x with k | ⟨i, j⟩
  · cases k with
    | ofNat m =>
      cases m with
      | zero => exact Submodule.subset_span (Set.mem_singleton _)
      | succ m =>
        rw [show summandKind (.inl (Int.ofNat (m + 1))) = .posLoop from rfl,
          toeplitzSummand_posLoop]
        exact Submodule.subset_span ⟨m, by rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ]⟩
    | negSucc n => exact Submodule.subset_span ⟨n, rfl⟩
  · exact FMat_mem_FSubmodule K i j

private theorem toeplitzSummand_eq_span_fiber (s : ToeplitzSummand) :
    toeplitzSummand K s =
      Submodule.span K (unitalPathBasis K '' {x : ℤ ⊕ ℕ × ℕ | summandKind x = s}) := by
  apply le_antisymm
  · cases s with
    | scalar =>
      rw [toeplitzSummand_scalar, Submodule.span_le]
      rintro y rfl
      exact Submodule.subset_span ⟨.inl 0, rfl, unitalPathBasis_apply K (.inl 0)⟩
    | posLoop =>
      rw [toeplitzSummand_posLoop, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact Submodule.subset_span ⟨.inl ((m + 1 : ℕ) : ℤ),
        by change summandKind _ = _; rw [← Int.ofNat_eq_natCast]; rfl,
        by rw [unitalPathBasis_apply, unitalPathBasisElem_inl_succ]⟩
    | negLoop =>
      rw [toeplitzSummand_negLoop, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span
        ⟨.inl (Int.negSucc n), rfl, unitalPathBasis_apply K (.inl (Int.negSucc n))⟩
    | finitary =>
      rw [toeplitzSummand_finitary, FSubmodule_def, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Submodule.subset_span ⟨.inr (i, j), rfl, unitalPathBasis_apply K (.inr (i, j))⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [unitalPathBasis_apply, ← hx]
    exact unitalPathBasisElem_mem_toeplitzSummand K x

private theorem toeplitzSummand_eq_biSup (s : ToeplitzSummand) :
    toeplitzSummand K s =
      ⨆ x ∈ {x : ℤ ⊕ ℕ × ℕ | summandKind x = s}, K ∙ unitalPathBasis K x := by
  rw [toeplitzSummand_eq_span_fiber, Submodule.span_eq_iSup_of_singleton_spans, iSup_image]

/-- Four-way direct sum decomposition `T_K = K1 ⊕ (⨁_{n≥1} K e^n) ⊕ (⨁_{n≥1} K (e^*)^n) ⊕ F`
(`lem:path-basis`). -/
theorem isInternal_toeplitzSummand : DirectSum.IsInternal (toeplitzSummand K) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have hli : iSupIndep (fun x : ℤ ⊕ ℕ × ℕ ↦ K ∙ unitalPathBasis K x) :=
      (unitalPathBasis K).linearIndependent.iSupIndep_span_singleton
    rw [iSupIndep_def]
    intro s
    rw [toeplitzSummand_eq_biSup]
    have hrest : (⨆ t, ⨆ (_ : t ≠ s), toeplitzSummand K t) ≤
        ⨆ x ∈ {x : ℤ ⊕ ℕ × ℕ | summandKind x ≠ s}, K ∙ unitalPathBasis K x := by
      refine iSup₂_le fun t ht ↦ ?_
      rw [toeplitzSummand_eq_biSup]
      refine iSup₂_le fun x hx ↦ ?_
      have hxs : summandKind x ≠ s := by rw [Set.mem_ofPred_eq.mp hx]; exact ht
      exact le_iSup₂ (f := fun x (_ : x ∈ {x | summandKind x ≠ s}) ↦ K ∙ unitalPathBasis K x)
        x hxs
    refine (hli.disjoint_biSup_biSup ?_).mono_right hrest
    exact Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ hx2 hx1
  · rw [eq_top_iff, ← (unitalPathBasis K).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [unitalPathBasis_apply]
    exact Submodule.mem_iSup_of_mem (summandKind x) (unitalPathBasisElem_mem_toeplitzSummand K x)

/-- The `K`-basis `{F_{ij} | i, j : ℕ}` of `FSubmodule K` (`lem:matrix-units`). -/
noncomputable def FBasis : Module.Basis (ℕ × ℕ) K (FSubmodule K) :=
  Module.Basis.mk
    (v := fun p : ℕ × ℕ ↦ ⟨FMat K p.1 p.2, FMat_mem_FSubmodule K p.1 p.2⟩)
    (by
      have hli : LinearIndependent K (fun p : ℕ × ℕ ↦ pathBasisElem K (.inr p)) :=
        (linearIndependent_pathBasisElem K).comp Sum.inr Sum.inr_injective
      exact LinearIndependent.of_comp (FSubmodule K).subtype hli)
    (by
      rintro ⟨x, hx⟩ _
      have hx' := hx
      rw [FSubmodule_def] at hx'
      refine Submodule.span_induction (p := fun y hy ↦
        (⟨y, by rw [FSubmodule_def]; exact hy⟩ : FSubmodule K) ∈
          Submodule.span K (Set.range fun p : ℕ × ℕ ↦
            (⟨FMat K p.1 p.2, FMat_mem_FSubmodule K p.1 p.2⟩ : FSubmodule K)))
        ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      · exact Submodule.zero_mem _
      · intro a b ha hb ha' hb'
        exact Submodule.add_mem _ ha' hb'
      · intro r a ha ha'
        exact Submodule.smul_mem _ r ha')

@[simp] theorem FBasis_apply (p : ℕ × ℕ) :
    (FBasis K p : ToeplitzAlgebra K) = FMat K p.1 p.2 := by
  change ((Module.Basis.mk _ _ p : FSubmodule K) : ToeplitzAlgebra K) = _
  exact congrArg Subtype.val (congrFun (Module.Basis.coe_mk _ _) p)

private def toFNonUnitalAlg (x : FSubmodule K) : ↥(FNonUnitalAlg K) :=
  ⟨x.1, (mem_FNonUnitalAlg_iff K).mpr x.2⟩

private theorem toFNonUnitalAlg_zero : toFNonUnitalAlg K 0 = 0 := rfl
private theorem toFNonUnitalAlg_add (x y : FSubmodule K) :
    toFNonUnitalAlg K (x + y) = toFNonUnitalAlg K x + toFNonUnitalAlg K y := rfl
private theorem toFNonUnitalAlg_smul (r : K) (x : FSubmodule K) :
    toFNonUnitalAlg K (r • x) = r • toFNonUnitalAlg K x := rfl

private noncomputable def FEquivToFun (x : ↥(FNonUnitalAlg K)) : Matrix.FinSuppMatrix ℕ K :=
  ⟨(FBasis K).repr ⟨x.1, (mem_FNonUnitalAlg_iff K).mp x.2⟩⟩

private theorem FEquivToFun_entry (x : ↥(FNonUnitalAlg K)) (i j : ℕ) :
    (FEquivToFun K x).entry i j =
      ((FBasis K).repr ⟨x.1, (mem_FNonUnitalAlg_iff K).mp x.2⟩) (i, j) := by
  rw [FEquivToFun, Matrix.FinSuppMatrix.entry_def]

private theorem FEquivToFun_zero : FEquivToFun K 0 = 0 := by
  ext i j
  rw [FEquivToFun_entry]
  change ((FBasis K).repr 0) (i, j) = (0 : Matrix.FinSuppMatrix ℕ K).entry i j
  rw [LinearEquiv.map_zero ((FBasis K).repr), Matrix.FinSuppMatrix.entry_def,
    Matrix.FinSuppMatrix.toFinsupp_zero]

private theorem FEquivToFun_add (x y : ↥(FNonUnitalAlg K)) :
    FEquivToFun K (x + y) = FEquivToFun K x + FEquivToFun K y := by
  ext i j
  rw [Matrix.FinSuppMatrix.entry_add, FEquivToFun_entry, FEquivToFun_entry, FEquivToFun_entry]
  have hsum : (⟨(x + y).1, (mem_FNonUnitalAlg_iff K).mp (x + y).2⟩ : FSubmodule K) =
      ⟨x.1, (mem_FNonUnitalAlg_iff K).mp x.2⟩ + ⟨y.1, (mem_FNonUnitalAlg_iff K).mp y.2⟩ := rfl
  rw [hsum, LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply]

private theorem FEquivToFun_smul (r : K) (x : ↥(FNonUnitalAlg K)) :
    FEquivToFun K (r • x) = r • FEquivToFun K x := by
  ext i j
  rw [Matrix.FinSuppMatrix.entry_smul, FEquivToFun_entry, FEquivToFun_entry, smul_eq_mul]
  have hsmul : (⟨(r • x).1, (mem_FNonUnitalAlg_iff K).mp (r • x).2⟩ : FSubmodule K) =
      r • ⟨x.1, (mem_FNonUnitalAlg_iff K).mp x.2⟩ := rfl
  rw [hsmul, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem FEquivToFun_FBasis (p : ℕ × ℕ) :
    FEquivToFun K (toFNonUnitalAlg K (FBasis K p)) =
      Matrix.FinSuppMatrix.single p.1 p.2 (1 : K) := by
  ext r s
  rw [FEquivToFun_entry]
  change ((FBasis K).repr (FBasis K p)) (r, s) = _
  rw [(FBasis K).repr_self, Matrix.FinSuppMatrix.entry_def,
    Matrix.FinSuppMatrix.toFinsupp_single]

private theorem FEquivToFun_mul_FBasis (p q : ℕ × ℕ) :
    FEquivToFun K (toFNonUnitalAlg K (FBasis K p) * toFNonUnitalAlg K (FBasis K q)) =
      FEquivToFun K (toFNonUnitalAlg K (FBasis K p)) *
        FEquivToFun K (toFNonUnitalAlg K (FBasis K q)) := by
  rw [FEquivToFun_FBasis, FEquivToFun_FBasis]
  have hprod : ((toFNonUnitalAlg K (FBasis K p) * toFNonUnitalAlg K (FBasis K q) :
      ↥(FNonUnitalAlg K)) : ToeplitzAlgebra K) = FMat K p.1 p.2 * FMat K q.1 q.2 := by
    change (FBasis K p : ToeplitzAlgebra K) * (FBasis K q : ToeplitzAlgebra K) = _
    rw [FBasis_apply, FBasis_apply]
  by_cases hpq : p.2 = q.1
  · have hmul : toFNonUnitalAlg K (FBasis K p) * toFNonUnitalAlg K (FBasis K q) =
        toFNonUnitalAlg K (FBasis K (p.1, q.2)) := by
      ext
      rw [hprod, FMat_mul_FMat]
      simp only [hpq, ↓reduceIte]
      exact (FBasis_apply K (p.1, q.2)).symm
    rw [hmul, FEquivToFun_FBasis, hpq, Matrix.FinSuppMatrix.single_mul_single_same, mul_one]
  · have hmul : toFNonUnitalAlg K (FBasis K p) * toFNonUnitalAlg K (FBasis K q) = 0 := by
      ext; rw [hprod, FMat_mul_FMat]; simp only [hpq, ↓reduceIte]; rfl
    rw [hmul, FEquivToFun_zero, Matrix.FinSuppMatrix.single_mul_single_of_ne hpq]

private theorem FEquivToFun_mul_left_FBasis (p : ℕ × ℕ) (y : FSubmodule K) :
    FEquivToFun K (toFNonUnitalAlg K (FBasis K p) * toFNonUnitalAlg K y) =
      FEquivToFun K (toFNonUnitalAlg K (FBasis K p)) * FEquivToFun K (toFNonUnitalAlg K y) := by
  have hy : y ∈ Submodule.span K (Set.range (FBasis K)) :=
    (FBasis K).span_eq.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun z _ ↦
    FEquivToFun K (toFNonUnitalAlg K (FBasis K p) * toFNonUnitalAlg K z) =
      FEquivToFun K (toFNonUnitalAlg K (FBasis K p)) * FEquivToFun K (toFNonUnitalAlg K z))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨q, rfl⟩
    exact FEquivToFun_mul_FBasis K p q
  · rw [toFNonUnitalAlg_zero, mul_zero, FEquivToFun_zero, mul_zero]
  · intro u v _ _ hu hv
    rw [toFNonUnitalAlg_add, mul_add, FEquivToFun_add, FEquivToFun_add, mul_add, hu, hv]
  · intro r u _ hu
    rw [toFNonUnitalAlg_smul, mul_smul_comm, FEquivToFun_smul, FEquivToFun_smul,
      mul_smul_comm, hu]

private theorem FEquivToFun_mul (a b : ↥(FNonUnitalAlg K)) :
    FEquivToFun K (a * b) = FEquivToFun K a * FEquivToFun K b := by
  let x : FSubmodule K := ⟨a.1, (mem_FNonUnitalAlg_iff K).mp a.2⟩
  let y : FSubmodule K := ⟨b.1, (mem_FNonUnitalAlg_iff K).mp b.2⟩
  have ha : toFNonUnitalAlg K x = a := Subtype.ext rfl
  have hb : toFNonUnitalAlg K y = b := Subtype.ext rfl
  rw [← ha, ← hb]
  have hx : x ∈ Submodule.span K (Set.range (FBasis K)) :=
    (FBasis K).span_eq.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun z _ ↦
    FEquivToFun K (toFNonUnitalAlg K z * toFNonUnitalAlg K y) =
      FEquivToFun K (toFNonUnitalAlg K z) * FEquivToFun K (toFNonUnitalAlg K y))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, rfl⟩
    exact FEquivToFun_mul_left_FBasis K p y
  · rw [toFNonUnitalAlg_zero, zero_mul, FEquivToFun_zero, zero_mul]
  · intro u v _ _ hu hv
    rw [toFNonUnitalAlg_add, add_mul, FEquivToFun_add, FEquivToFun_add, add_mul, hu, hv]
  · intro r u _ hu
    rw [toFNonUnitalAlg_smul, smul_mul_assoc, FEquivToFun_smul, FEquivToFun_smul,
      smul_mul_assoc, hu]

/-- Non-unital `K`-algebra isomorphism `F ≃ₙₐ[K] FinSuppMatrix ℕ K` (`lem:matrix-units`). -/
noncomputable def FNonUnitalAlgEquiv :
    ↥(FNonUnitalAlg K) ≃ₙₐ[K] Matrix.FinSuppMatrix ℕ K where
  toFun := FEquivToFun K
  invFun M := ⟨((FBasis K).repr.symm M.toFinsupp).1,
    (mem_FNonUnitalAlg_iff K).mpr ((FBasis K).repr.symm M.toFinsupp).2⟩
  left_inv x := by
    ext
    change (((FBasis K).repr.symm ((FBasis K).repr ⟨x.1, (mem_FNonUnitalAlg_iff K).mp x.2⟩)).1 :
      ToeplitzAlgebra K) = x.1
    simp
  right_inv M := by
    ext i j
    rw [FEquivToFun_entry]
    change (((FBasis K).repr ((FBasis K).repr.symm M.toFinsupp)) (i, j)) = M.entry i j
    simp [Matrix.FinSuppMatrix.entry_def]
  map_add' := FEquivToFun_add K
  map_smul' := FEquivToFun_smul K
  map_mul' := FEquivToFun_mul K

@[simp] theorem FNonUnitalAlgEquiv_apply_FMat (i j : ℕ) :
    FNonUnitalAlgEquiv K ⟨FMat K i j, (mem_FNonUnitalAlg_iff K).mpr (FMat_mem_FSubmodule K i j)⟩ =
      Matrix.FinSuppMatrix.single i j (1 : K) := by
  have h : (⟨FMat K i j, (mem_FNonUnitalAlg_iff K).mpr (FMat_mem_FSubmodule K i j)⟩ :
      ↥(FNonUnitalAlg K)) = toFNonUnitalAlg K (FBasis K (i, j)) :=
    Subtype.ext (FBasis_apply K (i, j)).symm
  change FEquivToFun K _ = _
  rw [h, FEquivToFun_FBasis]

@[simp] theorem FNonUnitalAlgEquiv_symm_single (i j : ℕ) (c : K) :
    ((FNonUnitalAlgEquiv K).symm (Matrix.FinSuppMatrix.single i j c) : ToeplitzAlgebra K) =
      c • FMat K i j := by
  have h : Matrix.FinSuppMatrix.single i j c =
      c • FNonUnitalAlgEquiv K ⟨FMat K i j,
        (mem_FNonUnitalAlg_iff K).mpr (FMat_mem_FSubmodule K i j)⟩ := by
    rw [FNonUnitalAlgEquiv_apply_FMat, ← Matrix.FinSuppMatrix.single_smul, smul_eq_mul, mul_one]
  rw [h, ← map_smul, NonUnitalAlgEquiv.symm_apply_apply]
  rfl

theorem shiftRep_eq_ofFinSupp_FNonUnitalAlgEquiv (x : ToeplitzAlgebra K) (hx : x ∈ FSubmodule K) :
    shiftRep K x = Matrix.RcfMatrix.ofFinSupp K
      (FNonUnitalAlgEquiv K ⟨x, (mem_FNonUnitalAlg_iff K).mpr hx⟩) := by
  have hx' : (⟨x, hx⟩ : FSubmodule K) ∈ Submodule.span K (Set.range (FBasis K)) :=
    (FBasis K).span_eq.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦ shiftRep K y.1 =
      Matrix.RcfMatrix.ofFinSupp K (FNonUnitalAlgEquiv K (toFNonUnitalAlg K y))) ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    have hbas : toFNonUnitalAlg K (FBasis K (i, j)) =
        ⟨FMat K i j, (mem_FNonUnitalAlg_iff K).mpr (FMat_mem_FSubmodule K i j)⟩ :=
      Subtype.ext (FBasis_apply K (i, j))
    rw [FBasis_apply, hbas, shiftRep_FMat, FNonUnitalAlgEquiv_apply_FMat,
      Matrix.RcfMatrix.ofFinSupp_single]
  · change shiftRep K 0 = Matrix.RcfMatrix.ofFinSupp K (FNonUnitalAlgEquiv K 0)
    simp only [map_zero]
  · intro u v _ _ hu hv
    change shiftRep K (u.1 + v.1) = Matrix.RcfMatrix.ofFinSupp K
      (FNonUnitalAlgEquiv K (toFNonUnitalAlg K u + toFNonUnitalAlg K v))
    rw [map_add, map_add, map_add, hu, hv]
  · intro r u _ hu
    change shiftRep K (r • u.1) =
      Matrix.RcfMatrix.ofFinSupp K (FNonUnitalAlgEquiv K (r • toFNonUnitalAlg K u))
    rw [map_smul, map_smul, map_smul, hu]

theorem shiftRep_FSubmodule_entry (x : ToeplitzAlgebra K) (hx : x ∈ FSubmodule K) (i j : ℕ) :
    (shiftRep K x).entry i j =
      (FNonUnitalAlgEquiv K ⟨x, (mem_FNonUnitalAlg_iff K).mpr hx⟩).entry i j := by
  rw [shiftRep_eq_ofFinSupp_FNonUnitalAlgEquiv K x hx, Matrix.RcfMatrix.entry_ofFinSupp]

private theorem sum_repr_unitalPathBasisElem (x : ToeplitzAlgebra K) :
    (∑ p ∈ ((unitalPathBasis K).repr x).support,
      ((unitalPathBasis K).repr x) p • unitalPathBasisElem K p) = x := by
  have hr := (unitalPathBasis K).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hr
  rw [unitalPathBasis_apply]

/-- The shift representation `Φ : ToeplitzAlgebra K →ₐ[K] Matrix.RcfMatrix ℕ K` is injective
(faithful). -/
theorem shiftRep_injective : Function.Injective (shiftRep K) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let c := (unitalPathBasis K).repr x
  have hsum : (∑ p ∈ c.support, c p • unitalPathBasisElem K p) = x :=
    sum_repr_unitalPathBasisElem K x
  let bound : ℕ :=
    c.support.sup fun p ↦ match p with
      | .inl (Int.negSucc n) => n + 2
      | .inl (Int.ofNat _) => 1
      | .inr (_, col) => col + 1
  let j : ℕ := bound + 1
  have hj_pos : 1 ≤ j := by omega
  have hinl : ∀ k : ℤ, Sum.inl k ∈ c.support → c (.inl k) = 0 := by
    intro k hk
    have hkn : ∀ n : ℕ, k = Int.negSucc n → n + 1 ≤ j := by
      rintro n rfl
      have hle : n + 2 ≤ bound := Finset.le_sup (f := fun p ↦ match p with
        | .inl (Int.negSucc m) => m + 2
        | .inl (Int.ofNat _) => 1
        | .inr (_, col) => col + 1) hk
      omega
    let i : ℕ := ((j : ℤ) + k).toNat
    have hi_int : (i : ℤ) = (j : ℤ) + k := by
      refine Int.toNat_of_nonneg ?_
      cases k with
      | ofNat m => simp only [Int.ofNat_eq_natCast]; omega
      | negSucc n =>
        have hle := hkn n rfl
        have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        omega
    have hent := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry i j) hx
    rw [Matrix.RcfMatrix.entry_zero, ← hsum, map_sum, Matrix.RcfMatrix.entry_sum] at hent
    have hterm : ∀ p ∈ c.support,
        (shiftRep K (c p • unitalPathBasisElem K p)).entry i j =
          if p = .inl k then c (.inl k) else 0 := by
      intro p hp
      rcases p with m | ⟨r, col⟩
      · have hm : ∀ n : ℕ, m = Int.negSucc n → n + 1 + 1 ≤ j := by
          rintro n rfl
          have hle : n + 2 ≤ bound := Finset.le_sup (f := fun p ↦ match p with
            | .inl (Int.negSucc s) => s + 2
            | .inl (Int.ofNat _) => 1
            | .inr (_, col) => col + 1) hp
          omega
        cases m with
        | ofNat a =>
          cases a with
          | zero =>
            classical
            simp only [Int.ofNat_eq_natCast, Nat.cast_zero]
            rw [unitalPathBasisElem_inl_zero, map_smul, map_one, Matrix.RcfMatrix.entry_smul,
              Matrix.RcfMatrix.entry_one, smul_eq_mul]
            have hiff : i = j ↔ (Sum.inl (0 : ℤ) : ℤ ⊕ ℕ × ℕ) = Sum.inl k := by
              constructor
              · intro hij; congr 1; omega
              · rintro ⟨⟩; omega
            by_cases hij : i = j
            · simp [hij, hiff.mp hij]
            · have hne : (Sum.inl (0 : ℤ) : ℤ ⊕ ℕ × ℕ) ≠ Sum.inl k := fun h ↦ hij (hiff.mpr h)
              simp [hij, hne]
          | succ a =>
            simp only [Int.ofNat_eq_natCast]
            rw [unitalPathBasisElem_inl_succ, map_smul, Matrix.RcfMatrix.entry_smul,
              shiftRep_eGen_pow_entry K (a + 1) (Nat.succ_pos a), smul_eq_mul]
            have hiff : (1 ≤ j ∧ i = j + (a + 1)) ↔ (a : ℤ) + 1 = k := by
              constructor
              · rintro ⟨_, hi⟩; omega
              · intro h; exact ⟨hj_pos, by omega⟩
            by_cases hcond : 1 ≤ j ∧ i = j + (a + 1)
            · have heq := hiff.mp hcond
              simp [hcond, heq]
            · have hne : (a : ℤ) + 1 ≠ k := fun h ↦ hcond (hiff.mpr h)
              simp [hcond, hne]
        | negSucc n =>
          have hnj := hm n rfl
          rw [unitalPathBasisElem_inl_negSucc, map_smul, Matrix.RcfMatrix.entry_smul,
            shiftRep_eStar_pow_entry K (n + 1) (Nat.succ_pos n), smul_eq_mul]
          have hiff : (n + 1 + 1 ≤ j ∧ i + (n + 1) = j) ↔ Int.negSucc n = k := by
            constructor
            · rintro ⟨_, hi⟩; have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl; omega
            · intro h; have hnk : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl; exact ⟨hnj, by omega⟩
          by_cases hcond : n + 1 + 1 ≤ j ∧ i + (n + 1) = j
          · have heq := hiff.mp hcond
            simp only [hcond]; simp [heq]
          · have hne : Int.negSucc n ≠ k := fun h ↦ hcond (hiff.mpr h)
            simp only [hcond, ↓reduceIte]; simp [hne]
      · have hcol : col + 1 ≤ bound := Finset.le_sup (f := fun p ↦ match p with
          | .inl (Int.negSucc m) => m + 2
          | .inl (Int.ofNat _) => 1
          | .inr (_, col') => col' + 1) hp
        have hcol_ne : col ≠ j := by omega
        classical
        rw [unitalPathBasisElem_inr, map_smul, shiftRep_FMat, Matrix.RcfMatrix.entry_smul,
          Matrix.RcfMatrix.entry_single, smul_eq_mul]
        simp [hcol_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hent
    simp only [hk, ↓reduceIte] at hent
    exact hent
  have hx_in_F : x ∈ FSubmodule K := by
    rw [← hsum]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rcases p with k | ⟨r, col⟩
    · simp [hinl k hp]
    · exact Submodule.smul_mem _ _ (FMat_mem_FSubmodule K r col)
  have hequiv : FNonUnitalAlgEquiv K ⟨x, (mem_FNonUnitalAlg_iff K).mpr hx_in_F⟩ = 0 := by
    ext i j
    rw [← shiftRep_FSubmodule_entry K x hx_in_F i j, hx]
    rfl
  have hx0 : (⟨x, (mem_FNonUnitalAlg_iff K).mpr hx_in_F⟩ : ↥(FNonUnitalAlg K)) = 0 :=
    (FNonUnitalAlgEquiv K).injective (by simpa using hequiv)
  exact congrArg Subtype.val hx0

/-- An element of `ToeplitzAlgebra K` lies in `ker (laurentHom K)` iff it lies in `FSubmodule K`
(`lem:quotient`). -/
@[simp] theorem mem_ker_laurentHom_iff {x : ToeplitzAlgebra K} :
    laurentHom K x = 0 ↔ x ∈ FSubmodule K := by
  constructor
  · intro hx
    let c := (unitalPathBasis K).repr x
    have hsum : (∑ p ∈ c.support, c p • unitalPathBasisElem K p) = x :=
      sum_repr_unitalPathBasisElem K x
    have hrho := congrArg (laurentHom K) hsum
    rw [hx, map_sum] at hrho
    have hinl : ∀ k : ℤ, Sum.inl k ∈ c.support → c (.inl k) = 0 := by
      intro k hk
      have hcoeff := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff k) hrho
      rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum] at hcoeff
      change (Finsupp.applyAddHom k)
          (∑ p ∈ c.support, (laurentHom K (c p • unitalPathBasisElem K p)).coeff) =
        (Finsupp.applyAddHom k) 0 at hcoeff
      rw [map_sum, map_zero] at hcoeff
      simp only [Finsupp.applyAddHom_apply] at hcoeff
      have hterm : ∀ p ∈ c.support,
          (laurentHom K (c p • unitalPathBasisElem K p)).coeff k =
            if p = .inl k then c (.inl k) else 0 := by
        intro p _
        rcases p with m | ⟨r, col⟩
        · rw [map_smul, laurentHom_unitalPathBasisElem_inl, smul_eq_C_mul, ← single_eq_C_mul_T,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          by_cases hmk : m = k
          · subst hmk; simp
          · simp [hmk]
        · rw [unitalPathBasisElem_inr, map_smul, laurentHom_FMat, smul_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          simp only [reduceCtorEq, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
      simp only [hk, ↓reduceIte] at hcoeff
      exact hcoeff
    rw [← hsum]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rcases p with k | ⟨r, col⟩
    · simp [hinl k hp]
    · exact Submodule.smul_mem _ _ (FMat_mem_FSubmodule K r col)
  · exact laurentHom_eq_zero_of_mem_FSubmodule K

/-- The kernel of `laurentHom K` equals the two-sided ideal `FIdeal K = I(w)` (`lem:quotient`). -/
theorem ker_laurentHom_eq_FIdeal :
    RingHom.ker (laurentHom K) = (FIdeal K).asIdeal := by
  ext x
  rw [RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal, mem_FIdeal_iff_mem_FSubmodule,
    mem_ker_laurentHom_iff]

/-- The quotient `K`-algebra isomorphism `T_K / F ≃ₐ[K] K[T;T⁻¹]` (`lem:quotient`). -/
noncomputable def quotientEquivLaurent :
    (ToeplitzAlgebra K ⧸ (FIdeal K).asIdeal) ≃ₐ[K] K[T;T⁻¹] :=
  (Ideal.quotientEquivAlgOfEq K (ker_laurentHom_eq_FIdeal K).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (laurentHom_surjective K))

@[simp] theorem quotientEquivLaurent_mk (x : ToeplitzAlgebra K) :
    quotientEquivLaurent K (Ideal.Quotient.mk (FIdeal K).asIdeal x) = laurentHom K x := by
  rw [quotientEquivLaurent, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

end PathBasisAndQuotient

end Papers.arxiv_2609_04745
