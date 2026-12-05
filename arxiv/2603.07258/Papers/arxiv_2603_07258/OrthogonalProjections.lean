/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07258.MobiusProjections

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Orthogonal Projections onto Tensor Products of Möbius Functions

Formalization of Sections 5.1.1 and 5.1.2 ("Tensor product of two Möbius functions" and "Tensor
product of more Möbius functions") of Ronald R. Coifman and Jacques Peyrière, *Blaschke products
and unwinding in higher dimensions* (`arXiv:2603.07258`), under standard Lean axioms.

## Main declarations

* `mobiusShiftOp_comm`, `mobiusShiftOp_comm_mobiusProjOrthOp`, `mobiusProjOrthOp_comm`:
  commutativity of distinct-coordinate Möbius shifts and orthogonal projections.
* `finsetMobiusShiftOp`, `finsetMobiusProjOp`, `tensorMobiusOp`, `tensorMobiusSubspace`,
  `tensorMobiusPoly`: tensor-product Möbius operators, invariant subspaces, and admissible
  polynomial carriers.
* `starProjection_tensorMobiusSubspace`, `starProjection_tensorMobiusSubspace_orthogonal`,
  `evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal`: general `d`-D inclusion-exclusion
  projection formulas.
* `starProjection_tensorMobiusSubspace_two`, `starProjection_tensorMobiusSubspace_orthogonal_two`,
  `evalPolydisk_starProjection_tensorMobiusSubspace_two`,
  `evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal_two`,
  `counterexample_twoD_proj_blaschkeSubspace_literal`,
  `counterexample_twoD_proj_orthogonal_literal`: 2D projection formulas and compiling
  counterexamples to literal lines 306 and 312–314 of `Blaschke-nD.tex`.

## Source correspondence

Corresponds to Sections 5.1.1 and 5.1.2 of `Blaschke-nD.tex` (`arXiv:2603.07258`, lines 294–331).

## Formalization Notes

Two displays in Section 5.1.1 (`Blaschke-nD.tex`, lines 306 and 312–314) contain algebraic typos
disproved by `counterexample_twoD_proj_blaschkeSubspace_literal` and
`counterexample_twoD_proj_orthogonal_literal`; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

private theorem norm_sq_eq_mul_conj (x : ℂ) : ((‖x‖ : ℂ) ^ 2) = x * conj x := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private theorem conj_ne_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) : conj x ≠ 0 :=
  fun h ↦ hx (by simpa using congrArg conj h)

/-! ### Section 1: Commuting projections and `d`-D inclusion-exclusion -/

theorem mobiusShiftOp_comm {d : ℕ} (i j : Fin d) (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    mobiusShiftOp i a ha ∘L mobiusShiftOp j b hb =
      mobiusShiftOp j b hb ∘L mobiusShiftOp i a ha :=
  ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <| eq_zero_of_forall_evalPolydisk_eq_zero
    fun z hz ↦ by
      rw [evalPolydisk_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        evalPolydisk_mobiusShiftOp i a ha _ hz, evalPolydisk_mobiusShiftOp j b hb _ hz,
        evalPolydisk_mobiusShiftOp j b hb _ hz, evalPolydisk_mobiusShiftOp i a ha _ hz]; ring

theorem mobiusShiftOp_comm_mobiusProjOrthOp {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    mobiusShiftOp i a ha ∘L mobiusProjOrthOp j b hb =
      mobiusProjOrthOp j b hb ∘L mobiusShiftOp i a ha :=
  ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <| eq_zero_of_forall_evalPolydisk_eq_zero
    fun z hz ↦ by
      rw [evalPolydisk_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        evalPolydisk_mobiusShiftOp i a ha _ hz, evalPolydisk_mobiusProjOrthOp j b hb _ hz,
        evalPolydisk_mobiusProjOrthOp j b hb _ hz,
        evalPolydisk_mobiusShiftOp i a ha _ (update_mem_polydiskSet hz j hb),
        Function.update_of_ne hij]; ring

theorem mobiusProjOrthOp_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    mobiusProjOrthOp i a ha ∘L mobiusProjOrthOp j b hb =
      mobiusProjOrthOp j b hb ∘L mobiusProjOrthOp i a ha :=
  ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <| eq_zero_of_forall_evalPolydisk_eq_zero
    fun z hz ↦ by
      rw [evalPolydisk_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        evalPolydisk_mobiusProjOrthOp i a ha _ hz,
        evalPolydisk_mobiusProjOrthOp j b hb _ (update_mem_polydiskSet hz i ha),
        evalPolydisk_mobiusProjOrthOp j b hb _ hz,
        evalPolydisk_mobiusProjOrthOp i a ha _ (update_mem_polydiskSet hz j hb),
        Function.update_of_ne hij.symm, Function.update_of_ne hij, Function.update_comm hij]; ring

private theorem commute_mobiusShiftOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise (fun i j ↦
      Commute (mobiusShiftOp i (a i) (ha i)) (mobiusShiftOp j (a j) (ha j))) :=
  fun i _ j _ _ ↦ mobiusShiftOp_comm i j (a i) (a j) (ha i) (ha j)

private theorem commute_mobiusProjOrthOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise (fun i j ↦
      Commute (mobiusProjOrthOp i (a i) (ha i)) (mobiusProjOrthOp j (a j) (ha j))) :=
  fun i _ j _ hij ↦ mobiusProjOrthOp_comm hij (a i) (a j) (ha i) (ha j)

private theorem commute_one_sub_mobiusProjOrthOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise (fun i j ↦
      Commute (1 - mobiusProjOrthOp i (a i) (ha i)) (1 - mobiusProjOrthOp j (a j) (ha j))) :=
  fun i _ j _ hij ↦
    ((Commute.one_left _).sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left (mobiusProjOrthOp_comm hij (a i) (a j) (ha i) (ha j)))

/-- Product of coordinate Möbius shifts `∏_{i ∈ S} M_{B_{a_i}}` on `H²_d`. -/
noncomputable def finsetMobiusShiftOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) : HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  S.noncommProd (fun i ↦ mobiusShiftOp i (a i) (ha i))
    ((commute_mobiusShiftOp a ha).mono fun _ _ ↦ Finset.mem_univ _)

/-- Product of commuting coordinate orthogonal projections `∏_{i ∈ S} P_i` on `H²_d`. -/
noncomputable def finsetMobiusProjOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) : HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  S.noncommProd (fun i ↦ mobiusProjOrthOp i (a i) (ha i))
    ((commute_mobiusProjOrthOp a ha).mono fun _ _ ↦ Finset.mem_univ _)

private noncomputable def finsetComplMobiusProjOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) : HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  S.noncommProd (fun i ↦ 1 - mobiusProjOrthOp i (a i) (ha i))
    ((commute_one_sub_mobiusProjOrthOp a ha).mono fun _ _ ↦ Finset.mem_univ _)

/-- Full `d`-D tensor product Möbius shift operator `∏_{i : Fin d} M_{B_{a_i}}` on `H²_d`. -/
noncomputable def tensorMobiusOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d := finsetMobiusShiftOp a ha Finset.univ

/-- The closed shift-invariant subspace `(∏_{i : Fin d} B_{a_i}) H²_d`. -/
noncomputable def tensorMobiusSubspace {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    Submodule ℂ (HardyPolydisk d) := LinearMap.range (tensorMobiusOp a ha).toLinearMap

theorem finsetMobiusShiftOp_isometry {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) : Isometry (finsetMobiusShiftOp a ha S) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [finsetMobiusShiftOp, Finset.noncommProd_empty]; exact isometry_id
  | insert i S hi ih =>
    rw [finsetMobiusShiftOp, Finset.noncommProd_insert_of_notMem S i _ _ hi]
    exact (mobiusShiftOp_isometry i (a i) (ha i)).comp ih

theorem tensorMobiusOp_isometry {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    Isometry (tensorMobiusOp a ha) := finsetMobiusShiftOp_isometry a ha Finset.univ

theorem isClosed_tensorMobiusSubspace {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    IsClosed (tensorMobiusSubspace a ha : Set (HardyPolydisk d)) :=
  (tensorMobiusOp_isometry a ha).isClosedEmbedding.isClosed_range

instance instHasOrthogonalProjection_tensorMobiusSubspace {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) : (tensorMobiusSubspace a ha).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_tensorMobiusSubspace a ha)

theorem evalPolydisk_tensorMobiusOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (tensorMobiusOp a ha f) z =
      (∏ i : Fin d, mobiusFun (a i) (z i)) * evalPolydisk f z := by
  suffices h : ∀ S : Finset (Fin d), evalPolydisk (finsetMobiusShiftOp a ha S f) z =
      (∏ i ∈ S, mobiusFun (a i) (z i)) * evalPolydisk f z from h Finset.univ
  intro S; classical
  induction S using Finset.induction_on with
  | empty => simp [finsetMobiusShiftOp]
  | insert i S hi ih =>
    rw [finsetMobiusShiftOp, Finset.noncommProd_insert_of_notMem S i _ _ hi]
    change evalPolydisk (mobiusShiftOp i (a i) (ha i) (finsetMobiusShiftOp a ha S f)) z = _
    rw [evalPolydisk_mobiusShiftOp i (a i) (ha i) _ hz, ih, Finset.prod_insert hi, mul_assoc]

/-- Multiplying `tensorMobiusOp a ha` by `(-1)^d` leaves the invariant subspace unchanged. -/
theorem range_neg_one_pow_smul_tensorMobiusOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    LinearMap.range ((((-1 : ℂ) ^ d) • tensorMobiusOp a ha).toLinearMap) =
      tensorMobiusSubspace a ha := by
  ext f
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply, tensorMobiusSubspace]
  refine ⟨fun ⟨g, h⟩ ↦ ⟨((-1 : ℂ) ^ d) • g, by rw [map_smul, h]⟩, fun ⟨g, h⟩ ↦
    ⟨((-1 : ℂ) ^ d) • g, by rw [map_smul, smul_smul, ← mul_pow]; simpa using h⟩⟩

/-- Pointwise evaluation of the iterated coordinate projection `(∏_{i ∈ S} P_i) f`. -/
theorem evalPolydisk_finsetMobiusProjOp {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (finsetMobiusProjOp a ha S f) z =
      (∏ i ∈ S, (1 - (‖a i‖ : ℂ) ^ 2) / (1 - conj (a i) * z i)) *
        evalPolydisk f (fun j ↦ if j ∈ S then a j else z j) := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty => simp [finsetMobiusProjOp]
  | insert i S hi ih =>
    rw [finsetMobiusProjOp, Finset.noncommProd_insert_of_notMem S i _ _ hi]
    change evalPolydisk (mobiusProjOrthOp i (a i) (ha i) (finsetMobiusProjOp a ha S f)) z = _
    rw [evalPolydisk_mobiusProjOrthOp i (a i) (ha i) _ hz,
      ih (update_mem_polydiskSet hz i (ha i)), Finset.prod_insert hi]
    have hprod : ∏ j ∈ S, (1 - (‖a j‖ : ℂ) ^ 2) / (1 - conj (a j) * Function.update z i (a i) j) =
        ∏ j ∈ S, (1 - (‖a j‖ : ℂ) ^ 2) / (1 - conj (a j) * z j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj))]
    have hpt : (fun j ↦ if j ∈ S then a j else Function.update z i (a i) j) =
        fun j ↦ if j ∈ insert i S then a j else z j := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    rw [hprod, hpt, mul_assoc]

private theorem mobiusShiftOp_comm_finsetComplMobiusProjOp {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) {i : Fin d} {S : Finset (Fin d)} (hi : i ∉ S) :
    mobiusShiftOp i (a i) (ha i) ∘L finsetComplMobiusProjOp a ha S =
      finsetComplMobiusProjOp a ha S ∘L mobiusShiftOp i (a i) (ha i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [finsetComplMobiusProjOp, Finset.noncommProd_empty]
    exact ContinuousLinearMap.ext fun f ↦ by simp
  | insert j S hj ih =>
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j S)
    have h1 : mobiusShiftOp i (a i) (ha i) ∘L (1 - mobiusProjOrthOp j (a j) (ha j)) =
        (1 - mobiusProjOrthOp j (a j) (ha j)) ∘L mobiusShiftOp i (a i) (ha i) :=
      ContinuousLinearMap.ext fun f ↦ by
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub]; congr 1
        exact congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T f)
          (mobiusShiftOp_comm_mobiusProjOrthOp hij (a i) (a j) (ha i) (ha j))
    have hstep : finsetComplMobiusProjOp a ha (insert j S) =
        (1 - mobiusProjOrthOp j (a j) (ha j)) ∘L finsetComplMobiusProjOp a ha S :=
      Finset.noncommProd_insert_of_notMem S j _ _ hj
    rw [hstep, ← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc,
      ih (fun h ↦ hi (Finset.mem_insert_of_mem h)), ← ContinuousLinearMap.comp_assoc]

private theorem finsetMobiusShiftOp_comp_adjoint {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) :
    finsetMobiusShiftOp a ha S ∘L ContinuousLinearMap.adjoint (finsetMobiusShiftOp a ha S) =
      finsetComplMobiusProjOp a ha S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [finsetMobiusShiftOp, finsetComplMobiusProjOp, Finset.noncommProd_empty,
      Finset.noncommProd_empty, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id]
  | insert i S hi ih =>
    have hQi : mobiusShiftOp i (a i) (ha i) ∘L
        ContinuousLinearMap.adjoint (mobiusShiftOp i (a i) (ha i)) =
        1 - mobiusProjOrthOp i (a i) (ha i) := by
      rw [← starProjection_mobiusSubspace_eq i (a i) (ha i), mobiusProjOrthOp_def,
        Submodule.starProjection_orthogonal']
      exact ContinuousLinearMap.ext fun f ↦ by simp
    have hstep : finsetComplMobiusProjOp a ha (insert i S) =
        (1 - mobiusProjOrthOp i (a i) (ha i)) ∘L finsetComplMobiusProjOp a ha S :=
      Finset.noncommProd_insert_of_notMem S i _ _ hi
    have hstepM : finsetMobiusShiftOp a ha (insert i S) =
        mobiusShiftOp i (a i) (ha i) ∘L finsetMobiusShiftOp a ha S :=
      Finset.noncommProd_insert_of_notMem S i _ _ hi
    let hcomm : ((insert i S : Finset (Fin d)) : Set (Fin d)).Pairwise
        (Function.onFun Commute fun j ↦ 1 - mobiusProjOrthOp j (a j) (ha j)) :=
      (commute_one_sub_mobiusProjOrthOp a ha).mono fun _ _ ↦ Finset.mem_univ _
    have hcommQ : finsetComplMobiusProjOp a ha S ∘L (1 - mobiusProjOrthOp i (a i) (ha i)) =
        (1 - mobiusProjOrthOp i (a i) (ha i)) ∘L finsetComplMobiusProjOp a ha S :=
      (Finset.noncommProd_insert_of_notMem' S i _ hcomm hi).symm.trans
        (Finset.noncommProd_insert_of_notMem S i _ hcomm hi)
    rw [hstepM, ContinuousLinearMap.adjoint_comp, hstep]
    calc mobiusShiftOp i (a i) (ha i) ∘L finsetMobiusShiftOp a ha S ∘L
          (ContinuousLinearMap.adjoint (finsetMobiusShiftOp a ha S) ∘L
            ContinuousLinearMap.adjoint (mobiusShiftOp i (a i) (ha i)))
        = (mobiusShiftOp i (a i) (ha i) ∘L finsetComplMobiusProjOp a ha S) ∘L
            ContinuousLinearMap.adjoint (mobiusShiftOp i (a i) (ha i)) := by
          simp only [ContinuousLinearMap.comp_assoc, ← ih]
      _ = finsetComplMobiusProjOp a ha S ∘L (1 - mobiusProjOrthOp i (a i) (ha i)) := by
          rw [mobiusShiftOp_comm_finsetComplMobiusProjOp a ha hi, ContinuousLinearMap.comp_assoc,
            hQi]
      _ = (1 - mobiusProjOrthOp i (a i) (ha i)) ∘L finsetComplMobiusProjOp a ha S := hcommQ

private theorem finsetComplMobiusProjOp_eq_sum {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (S : Finset (Fin d)) :
    finsetComplMobiusProjOp a ha S =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card • finsetMobiusProjOp a ha T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finsetComplMobiusProjOp, finsetMobiusProjOp]
  | insert i S hi ih =>
    have hstep : finsetComplMobiusProjOp a ha (insert i S) =
        (1 - mobiusProjOrthOp i (a i) (ha i)) ∘L finsetComplMobiusProjOp a ha S :=
      Finset.noncommProd_insert_of_notMem S i _ _ hi
    rw [hstep, ih, Finset.powerset_insert]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert i)) :=
      Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
        rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
        exact hi (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i U))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hdist : (1 - mobiusProjOrthOp i (a i) (ha i)) ∘L
          (∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card • finsetMobiusProjOp a ha T) =
          (∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card • finsetMobiusProjOp a ha T) -
            ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card •
              (mobiusProjOrthOp i (a i) (ha i) ∘L finsetMobiusProjOp a ha T) :=
        ContinuousLinearMap.ext fun f ↦ by
          simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, sum_apply,
            smul_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      rw [hdist, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hiT : i ∉ T := fun h ↦ hi (Finset.mem_powerset.mp hT h)
      have hins : finsetMobiusProjOp a ha (insert i T) =
          mobiusProjOrthOp i (a i) (ha i) ∘L finsetMobiusProjOp a ha T :=
        Finset.noncommProd_insert_of_notMem T i _ _ hiT
      rw [Finset.card_insert_of_notMem hiT, hins, pow_succ, mul_neg_one, neg_smul]
    · intro U hU V hV heq
      have hiU : i ∉ U := fun h ↦ hi (Finset.mem_powerset.mp hU h)
      have hiV : i ∉ V := fun h ↦ hi (Finset.mem_powerset.mp hV h)
      simpa [Finset.erase_insert hiU, Finset.erase_insert hiV] using
        congrArg (fun s : Finset (Fin d) ↦ s.erase i) heq

/-- Orthogonal projection onto `(∏_{i : Fin d} B_{a_i}) H²_d` expressed by inclusion-exclusion. -/
theorem starProjection_tensorMobiusSubspace {d : ℕ} (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (tensorMobiusSubspace a ha).starProjection =
      ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset,
        (-1 : ℂ) ^ T.card • finsetMobiusProjOp a ha T := by
  have hsub : tensorMobiusSubspace a ha = LinearMap.range (tensorMobiusOp a ha).toLinearMap := rfl
  have : (LinearMap.range (tensorMobiusOp a ha).toLinearMap).HasOrthogonalProjection :=
    hsub ▸ inferInstance
  rw [starProjection_congr hsub,
    starProjection_range_of_isometry (tensorMobiusOp a ha) (tensorMobiusOp_isometry a ha),
    tensorMobiusOp, finsetMobiusShiftOp_comp_adjoint, finsetComplMobiusProjOp_eq_sum]

/-- General `d`-D inclusion-exclusion formula for orthogonal projection onto
`((∏_{i : Fin d} B_{a_i}) H²_d)ᗮ`. -/
theorem starProjection_tensorMobiusSubspace_orthogonal {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) :
    (tensorMobiusSubspace a ha)ᗮ.starProjection =
      ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ (T.card - 1) • finsetMobiusProjOp a ha T := by
  classical
  rw [Submodule.starProjection_orthogonal', starProjection_tensorMobiusSubspace a ha,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.card_empty, pow_zero, one_smul, finsetMobiusProjOp, Finset.noncommProd_empty,
    sub_add_cancel_left]
  rw [← Finset.sum_neg_distrib, show (Finset.univ : Finset (Fin d)).powerset.erase ∅ =
      (Finset.univ : Finset (Fin d)).powerset.filter Finset.Nonempty by
    ext T; simp [Finset.nonempty_iff_ne_empty, and_comm]]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.mem_filter.mp hT).2
  rw [← neg_smul]; congr 1
  rw [show (-1 : ℂ) ^ T.card = (-1 : ℂ) ^ (T.card - 1) * (-1) by
    rw [← pow_succ, Nat.sub_add_cancel hpos]]; ring

/-- Pointwise `d`-D inclusion-exclusion formula for orthogonal projection onto
`((∏_{i : Fin d} B_{a_i}) H²_d)ᗮ`. -/
theorem evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk ((tensorMobiusSubspace a ha)ᗮ.starProjection f) z =
      ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ (T.card - 1) *
          (∏ i ∈ T, (1 - (‖a i‖ : ℂ) ^ 2) / (1 - conj (a i) * z i)) *
          evalPolydisk f (fun j ↦ if j ∈ T then a j else z j) := by
  rw [starProjection_tensorMobiusSubspace_orthogonal a ha, sum_apply,
    evalPolydisk_finset_sum _ _ hz]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [smul_apply, evalPolydisk_smul, evalPolydisk_finsetMobiusProjOp a ha T f hz, mul_assoc]

/-! ### Section 2: Admissible polynomial carrier `tensorMobiusPoly` and 2D formulas -/

private theorem degreeOf_prod_one_sub_C_mul_X {d : ℕ} (a : Fin d → ℂ)
    (hne : ∀ i, a i ≠ 0) (j : Fin d) :
    (∏ i : Fin d, (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i)).degreeOf j = 1 := by
  have hne_fac : ∀ i : Fin d,
      (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ≠ 0 :=
    fun i h0 ↦ by have := congrArg (MvPolynomial.eval 0) h0; simp at this
  have hdeg_sum : ∀ S : Finset (Fin d),
      (∏ i ∈ S, (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i)).degreeOf j =
        ∑ i ∈ S, (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i).degreeOf j := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        MvPolynomial.degreeOf_mul_eq (hne_fac i)
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hne_fac k), ih]
  rw [hdeg_sum Finset.univ]
  have hterm : ∀ i : Fin d,
      (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i).degreeOf j = if j = i then 1 else 0 :=
    fun i ↦ degreeOf_one_sub_C_mul_X i j (conj_ne_zero_of_ne_zero (hne i))
  simp_rw [hterm]; simp

private theorem recipPoly_prod_one_sub_C_mul_X {d : ℕ} (a : Fin d → ℂ) (hne : ∀ i, a i ≠ 0) :
    recipPoly (∏ i : Fin d, (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i)) =
      ∏ i : Fin d, (MvPolynomial.X i - MvPolynomial.C (a i)) := by
  refine mvPolynomial_eq_of_eval_distinguishedBoundary fun z hz ↦ ?_
  rw [recipPoly_eval_on_distinguishedBoundary _ hz, map_prod, map_prod, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [polyMultiDeg_apply, degreeOf_prod_one_sub_C_mul_X a hne i, pow_one]
  have hzmul : z i * conj (z i) = 1 := by
    rw [← norm_sq_eq_mul_conj, (mem_distinguishedBoundary_iff.mp hz) i]; norm_num
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Complex.conj_conj]
  linear_combination -a i * hzmul

/-- The tensor-product Möbius denominator polynomial `∏_{i : Fin d} (1 - conj(a_i) z_i) ∈ 𝒫_d`
for `0 < d` and `a : Fin d → ℂ` with `0 < ‖a i‖ < 1`. -/
noncomputable def tensorMobiusPoly {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hne : ∀ i, a i ≠ 0) : AdmissiblePoly d where
  poly := ∏ i : Fin d, (1 - MvPolynomial.C (conj (a i)) * MvPolynomial.X i)
  nonconst := fun h0 ↦ by
    have h1 := congrArg (fun f : Fin d →₀ ℕ ↦ f ⟨0, hd⟩) h0
    rw [polyMultiDeg_apply, degreeOf_prod_one_sub_C_mul_X a hne ⟨0, hd⟩] at h1; simp at h1
  no_zero_polydisk := fun z hz ↦ by
    rw [map_prod, Finset.prod_ne_zero_iff]; intro i _
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact one_sub_conj_mul_ne_zero (ha i) ((mem_polydiskSet_iff.mp hz) i).le
  no_zero_boundary := fun z hz ↦ by
    rw [map_prod, Finset.prod_ne_zero_iff]; intro i _
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact one_sub_conj_mul_ne_zero (ha i) ((mem_distinguishedBoundary_iff.mp hz) i).le
  relPrime_recip := by
    rw [recipPoly_prod_one_sub_C_mul_X a hne]
    exact IsRelPrime.prod_left fun i _ ↦ IsRelPrime.prod_right fun j _ ↦
      isRelPrime_one_sub_C_mul_X_X_sub_C i j (ha i) (hne i) (ha j)

theorem blaschkeFun_tensorMobiusPoly {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hne : ∀ i, a i ≠ 0) (z : Fin d → ℂ) :
    blaschkeFun (tensorMobiusPoly hd a ha hne) z = ∏ i : Fin d, mobiusFun (a i) (z i) := by
  rw [blaschkeFun_def, tensorMobiusPoly, recipPoly_prod_one_sub_C_mul_X a hne,
    map_prod, map_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [mobiusFun_apply]

theorem blaschkeMulOp_tensorMobiusPoly {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hne : ∀ i, a i ≠ 0) :
    blaschkeMulOp (tensorMobiusPoly hd a ha hne) = tensorMobiusOp a ha :=
  ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <| eq_zero_of_forall_evalPolydisk_eq_zero
    fun z hz ↦ by
      rw [evalPolydisk_sub, evalPolydisk_blaschkeMulOp _ _ hz,
        evalPolydisk_tensorMobiusOp a ha f hz, blaschkeFun_tensorMobiusPoly hd a ha hne z, sub_self]

theorem blaschkeSubspace_tensorMobiusPoly {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hne : ∀ i, a i ≠ 0) :
    blaschkeSubspace (tensorMobiusPoly hd a ha hne) = tensorMobiusSubspace a ha := by
  ext f
  simp only [mem_blaschkeSubspace_iff, tensorMobiusSubspace, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe, blaschkeMulOp_tensorMobiusPoly hd a ha hne]

/-! #### 2D formulas and counterexamples to literal 2D displays -/

theorem starProjection_tensorMobiusSubspace_two (a : Fin 2 → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (tensorMobiusSubspace a ha).starProjection =
      (1 - mobiusProjOrthOp 0 (a 0) (ha 0)) ∘L (1 - mobiusProjOrthOp 1 (a 1) (ha 1)) := by
  have hsub : tensorMobiusSubspace a ha = LinearMap.range (tensorMobiusOp a ha).toLinearMap := rfl
  have : (LinearMap.range (tensorMobiusOp a ha).toLinearMap).HasOrthogonalProjection :=
    hsub ▸ inferInstance
  rw [starProjection_congr hsub,
    starProjection_range_of_isometry (tensorMobiusOp a ha) (tensorMobiusOp_isometry a ha),
    tensorMobiusOp, finsetMobiusShiftOp_comp_adjoint,
    show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide, finsetComplMobiusProjOp,
    Finset.noncommProd_insert_of_notMem _ 0 _ _ (by decide), Finset.noncommProd_singleton]; rfl

theorem starProjection_tensorMobiusSubspace_orthogonal_two (a : Fin 2 → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (tensorMobiusSubspace a ha)ᗮ.starProjection =
      mobiusProjOrthOp 0 (a 0) (ha 0) + mobiusProjOrthOp 1 (a 1) (ha 1) -
        mobiusProjOrthOp 0 (a 0) (ha 0) ∘L mobiusProjOrthOp 1 (a 1) (ha 1) := by
  rw [Submodule.starProjection_orthogonal', starProjection_tensorMobiusSubspace_two a ha]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub]
  abel

/-- Exact 2D orthogonal projection onto `B H²_2` for `B = B_{a_0} B_{a_1}`. -/
theorem evalPolydisk_starProjection_tensorMobiusSubspace_two (a : Fin 2 → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (f : HardyPolydisk 2) {z : Fin 2 → ℂ} (hz : z ∈ polydiskSet 2) :
    evalPolydisk ((tensorMobiusSubspace a ha).starProjection f) z =
      evalPolydisk f z -
        ((1 - (‖a 0‖ : ℂ) ^ 2) / (1 - conj (a 0) * z 0)) * evalPolydisk f ![a 0, z 1] -
        ((1 - (‖a 1‖ : ℂ) ^ 2) / (1 - conj (a 1) * z 1)) * evalPolydisk f ![z 0, a 1] +
        (((1 - (‖a 0‖ : ℂ) ^ 2) * (1 - (‖a 1‖ : ℂ) ^ 2)) /
          ((1 - conj (a 0) * z 0) * (1 - conj (a 1) * z 1))) * evalPolydisk f a := by
  have hz0 : Function.update z 0 (a 0) = ![a 0, z 1] := by ext i; fin_cases i <;> simp
  have hz1 : Function.update z 1 (a 1) = ![z 0, a 1] := by ext i; fin_cases i <;> simp
  have hz01 : Function.update (![a 0, z 1]) 1 (a 1) = a := by ext i; fin_cases i <;> simp
  have hz0_mem : (![a 0, z 1] : Fin 2 → ℂ) ∈ polydiskSet 2 :=
    hz0 ▸ update_mem_polydiskSet hz 0 (ha 0)
  rw [starProjection_tensorMobiusSubspace_two a ha]
  have hexp : ((1 - mobiusProjOrthOp 0 (a 0) (ha 0)) ∘L (1 - mobiusProjOrthOp 1 (a 1) (ha 1))) f =
      f - mobiusProjOrthOp 0 (a 0) (ha 0) f - mobiusProjOrthOp 1 (a 1) (ha 1) f +
        mobiusProjOrthOp 0 (a 0) (ha 0) (mobiusProjOrthOp 1 (a 1) (ha 1) f) := by
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub]; abel
  rw [hexp, evalPolydisk_add, evalPolydisk_sub, evalPolydisk_sub,
    evalPolydisk_mobiusProjOrthOp 0 (a 0) (ha 0) f hz,
    evalPolydisk_mobiusProjOrthOp 1 (a 1) (ha 1) f hz,
    evalPolydisk_mobiusProjOrthOp 0 (a 0) (ha 0) _ hz, hz0, hz1,
    evalPolydisk_mobiusProjOrthOp 1 (a 1) (ha 1) f hz0_mem, hz01]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← mul_assoc, div_mul_div_comm]

/-- Exact 2D orthogonal projection onto `H²_2 ⊖ B H²_2` for `B = B_{a_0} B_{a_1}`. -/
theorem evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal_two (a : Fin 2 → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (f : HardyPolydisk 2) {z : Fin 2 → ℂ} (hz : z ∈ polydiskSet 2) :
    evalPolydisk ((tensorMobiusSubspace a ha)ᗮ.starProjection f) z =
      ((1 - (‖a 0‖ : ℂ) ^ 2) / (1 - conj (a 0) * z 0)) * evalPolydisk f ![a 0, z 1] +
        ((1 - (‖a 1‖ : ℂ) ^ 2) / (1 - conj (a 1) * z 1)) * evalPolydisk f ![z 0, a 1] -
        (((1 - (‖a 0‖ : ℂ) ^ 2) * (1 - (‖a 1‖ : ℂ) ^ 2)) /
          ((1 - conj (a 0) * z 0) * (1 - conj (a 1) * z 1))) * evalPolydisk f a := by
  rw [Submodule.starProjection_orthogonal_val, evalPolydisk_sub,
    evalPolydisk_starProjection_tensorMobiusSubspace_two a ha f hz]; ring

private theorem evalPolydisk_constVec_one {d : ℕ} {w : Fin d → ℂ} (hw : w ∈ polydiskSet d) :
    evalPolydisk (HardyMultidisk.constVec (Fin d) (1 : ℂ)) w = 1 := by
  rw [evalPolydisk_of_mem _ hw]; exact HardyMultidisk.evalAt_constVec _ _ 1

/-- Counterexample disproving the literal 2D `B H²_2`-projection display at `a₀ = a₁ = 1/2`,
`f = 1`, `z = (0, 0)`: the true projection evaluates to `1/16`, whereas the literal display
evaluates to `3/16`. -/
theorem counterexample_twoD_proj_blaschkeSubspace_literal :
    let a : Fin 2 → ℂ := ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
    let ha : ∀ i, ‖a i‖ < 1 := fun i ↦ by fin_cases i <;> simp [a] <;> norm_num
    let hne : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> simp [a]
    let P : AdmissiblePoly 2 := tensorMobiusPoly (by decide) a ha hne
    let f : HardyPolydisk 2 := HardyMultidisk.constVec (Fin 2) 1
    let z : Fin 2 → ℂ := 0
    evalPolydisk ((blaschkeSubspace P).starProjection f) z ≠
      ((1 - (‖a 1‖ : ℂ) ^ 2) / (1 - conj (a 1) * z 1)) *
        (evalPolydisk f ![z 0, a 1] -
          ((1 - (‖a 0‖ : ℂ) ^ 2) / (1 - conj (a 0) * z 0)) * evalPolydisk f a) := by
  intro a ha hne P f z
  have h1 : (![a 0, z 1] : Fin 2 → ℂ) ∈ polydiskSet 2 :=
    mem_polydiskSet_iff.mpr fun i ↦ by fin_cases i <;> simp [a, z]; norm_num
  have h2 : (![z 0, a 1] : Fin 2 → ℂ) ∈ polydiskSet 2 :=
    mem_polydiskSet_iff.mpr fun i ↦ by fin_cases i <;> simp [a, z]; norm_num
  rw [starProjection_congr (blaschkeSubspace_tensorMobiusPoly (by decide) a ha hne),
    evalPolydisk_starProjection_tensorMobiusSubspace_two a ha f (zero_mem_polydiskSet 2),
    evalPolydisk_constVec_one (zero_mem_polydiskSet 2), evalPolydisk_constVec_one h1,
    evalPolydisk_constVec_one h2, evalPolydisk_constVec_one (mem_polydiskSet_iff.mpr ha)]
  simp only [a, z, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]; norm_num

/-- Counterexample disproving the literal 2D `(B H²_2)ᗮ`-projection display at `a₀ = a₁ = 1/2`,
`f = 1`, `z = (0, 0)`: the true projection evaluates to `15/16`, whereas the literal display
evaluates to `25/16`. -/
theorem counterexample_twoD_proj_orthogonal_literal :
    let a : Fin 2 → ℂ := ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
    let ha : ∀ i, ‖a i‖ < 1 := fun i ↦ by fin_cases i <;> simp [a] <;> norm_num
    let hne : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> simp [a]
    let P : AdmissiblePoly 2 := tensorMobiusPoly (by decide) a ha hne
    let f : HardyPolydisk 2 := HardyMultidisk.constVec (Fin 2) 1
    let z : Fin 2 → ℂ := 0
    evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection f) z ≠
      ((1 - (‖a 1‖ : ℂ) ^ 2) / (1 - conj (a 1) * z 1)) * evalPolydisk f ![z 0, a 1] +
        ((((1 - (‖a 0‖ : ℂ)) ^ 2) * ((1 - (‖a 1‖ : ℂ)) ^ 2)) /
          ((1 - conj (a 0) * z 0) * (1 - conj (a 0) * z 0))) * evalPolydisk f a +
        ((1 - (‖a 0‖ : ℂ) ^ 2) / (1 - conj (a 0) * z 0)) * evalPolydisk f ![a 0, z 1] := by
  intro a ha hne P f z
  have h1 : (![a 0, z 1] : Fin 2 → ℂ) ∈ polydiskSet 2 :=
    mem_polydiskSet_iff.mpr fun i ↦ by fin_cases i <;> simp [a, z]; norm_num
  have h2 : (![z 0, a 1] : Fin 2 → ℂ) ∈ polydiskSet 2 :=
    mem_polydiskSet_iff.mpr fun i ↦ by fin_cases i <;> simp [a, z]; norm_num
  rw [starProjection_congr (congrArg Submodule.orthogonal
      (blaschkeSubspace_tensorMobiusPoly (by decide) a ha hne)),
    evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal_two a ha f
      (zero_mem_polydiskSet 2),
    evalPolydisk_constVec_one h1, evalPolydisk_constVec_one h2,
    evalPolydisk_constVec_one (mem_polydiskSet_iff.mpr ha)]
  simp only [a, z, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]; norm_num

end Papers.arxiv_2603_07258
