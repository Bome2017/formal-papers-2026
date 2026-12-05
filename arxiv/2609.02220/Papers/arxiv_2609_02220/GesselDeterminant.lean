module

/-
Source paper attribution (adapted work):
Title: Recurrences for permutations with long increasing subsequences
Authors / Creators: Manuel Kauers, Chen Wang
Source: arXiv:2609.02220v1 (submitted 2026-09-02, updated 2026-09-03),
https://arxiv.org/abs/2609.02220v1
Copyright © 2026 Manuel Kauers, Chen Wang (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
This work is provided without warranties (disclaimer of warranties, Section 5 of CC BY 4.0).
Adapted work: AI-generated Lean 4 formalization modified and adapted from the source preprint.
No endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2609_02220.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt

import PaperLib.Combinatorics.SymmetricFunction.Bases
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Rev
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.PowerSeries.Entire.Eval

/-!
# Gessel's Determinantal Identity for Permutations with Bounded LIS

This module formalizes Gessel's determinantal formula (Eq. (3)) from Section 2 of
Kauers and Wang, *Recurrences for permutations with long increasing subsequences*
(`arXiv:2609.02220v1`, submitted 2026-09-02, updated 2026-09-03), both as an exact formal power
series identity over `ℚ`
and analytically in terms of the modified Bessel function `Real.besselI`:

1. **Formal power series identity (`PermLIS.coeff_det_gesselMatrix`,
   `PermLIS.det_gesselMatrix_eq_mk_lisLeCount`)**:
   - Defines `PermLIS.besselEntry s` for `s : ℤ` and the `k × k` Toeplitz power-series matrix
     `PermLIS.gesselMatrix k` with `(i, j)` entry `besselEntry (i - j)`.
   - Factors `gesselMatrix k` modulo `X ^ (n + 1)` as a product `A * B` of `k × (n + k)` and
     `(n + k) × k` matrices, applies Cauchy–Binet (`Matrix.det_mul_eq_sum_fin_orderEmb`),
     evaluates Jacobi–Trudi determinants via the exponential specialization `h_r ↦ 1 / r!` on
     `TauCeti.SymmetricFunction ℚ` (yielding `f^λ / n!`), and conjugates partitions to prove
     `coeff n (gesselMatrix k).det = (lisLeCount n k : ℚ) / (n!)²` for all `n, k : ℕ`.
   - Deduces `(gesselMatrix k).det = 1 + PowerSeries.mk (fun n ↦ uCount k n / (n!)²)` and records
     the `n = 0` constant-term discrepancy `uCount k 0 = 0 ≠ 1 = coeff 0 (gesselMatrix k).det`.
2. **Analytic Bessel determinant identity (`PermLIS.hasSum_det_besselI_of_pos`,
   `PermLIS.det_besselI_eq_one_add_tsum_uCount_of_pos`)**:
   - Proves entireness of `PermLIS.besselEntryReal s` on `ℝ`, evaluates the matrix determinant via
     `PowerSeries.IsEntire.evalAtHom`, identifies `(besselEntryReal s).evalAt x` with
     $x^{s/2} I_s(2 \sqrt{x})$ for `0 < x` (and for `0 ≤ s` at all `x ≥ 0`), and establishes
     global `HasSum` convergence for all `x : ℝ` and the literal Bessel determinant identity for
     every `0 < x`.

## Main declarations

* `PermLIS.besselEntry`, `PermLIS.gesselMatrix`, `PermLIS.coeff_det_gesselMatrix`
* `PermLIS.det_gesselMatrix_eq_mk_lisLeCount`, `PermLIS.det_gesselMatrix_eq_one_add_mk_uCount`
* `PermLIS.coeff_zero_det_gesselMatrix_ne_uCount`
* `PermLIS.besselEntryReal`, `PermLIS.gesselRealMatrix`
* `PermLIS.besselEntryReal_evalAt_of_nonneg`, `PermLIS.besselEntryReal_evalAt_of_pos`,
  `PermLIS.besselEntryReal_evalAt_eq_tsum`
* `PermLIS.hasSum_det_gesselRealMatrix`
* `PermLIS.det_gesselRealMatrix_eq_one_add_tsum_uCount`
* `PermLIS.hasSum_det_besselI_of_pos`, `PermLIS.det_besselI_eq_one_add_tsum_uCount_of_pos`

## Source correspondence

* Section 2 (Eq. (3), `main.tex:136-151`): `PermLIS.besselEntry`,
  `PermLIS.gesselMatrix`, `PermLIS.coeff_det_gesselMatrix`,
  `PermLIS.det_gesselMatrix_eq_mk_lisLeCount`, `PermLIS.det_gesselMatrix_eq_one_add_mk_uCount`,
  `PermLIS.besselEntryReal_evalAt_eq_tsum`, `PermLIS.besselEntryReal_evalAt_of_pos`,
  `PermLIS.hasSum_det_gesselRealMatrix`, `PermLIS.hasSum_det_besselI_of_pos`,
  `PermLIS.det_besselI_eq_one_add_tsum_uCount_of_pos`.

-/

public section

namespace Papers.arxiv_2609_02220.PermLIS

open YoungDiagram

/-! ### Formal Power Series Entries and Gessel's Matrix -/

/-- The `(s)`-indexed formal power series entry of Gessel's determinant over `ℚ`:
$X^s \sum_{m \ge 0} \frac{X^m}{m!(m+s)!}$ for $s \ge 0$, and
$\sum_{m \ge 0} \frac{X^m}{m!(m-s)!}$ for $s < 0$. -/
noncomputable def besselEntry (s : ℤ) : PowerSeries ℚ :=
  if 0 ≤ s then
    PowerSeries.X ^ s.toNat *
      PowerSeries.mk fun m ↦ ((m.factorial * (m + s.toNat).factorial : ℕ) : ℚ)⁻¹
  else
    PowerSeries.mk fun m ↦ ((m.factorial * (m + (-s).toNat).factorial : ℕ) : ℚ)⁻¹

/-- Defining equation for `PermLIS.besselEntry`. -/
theorem besselEntry_def (s : ℤ) :
    besselEntry s =
      if 0 ≤ s then
        PowerSeries.X ^ s.toNat *
          PowerSeries.mk fun m ↦ ((m.factorial * (m + s.toNat).factorial : ℕ) : ℚ)⁻¹
      else
        PowerSeries.mk fun m ↦ ((m.factorial * (m + (-s).toNat).factorial : ℕ) : ℚ)⁻¹ := (rfl)

/-- Coefficient formula for `PermLIS.besselEntry s` at degree `p`. -/
theorem coeff_besselEntry (s : ℤ) (p : ℕ) :
    PowerSeries.coeff p (besselEntry s) =
      if 0 ≤ s then
        if s.toNat ≤ p then
          (((p - s.toNat).factorial * p.factorial : ℕ) : ℚ)⁻¹
        else 0
      else
        ((p.factorial * (p + (-s).toNat).factorial : ℕ) : ℚ)⁻¹ := by
  rw [besselEntry_def]
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte, PowerSeries.coeff_X_pow_mul']
    split_ifs with hp
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hp]
    · rfl
  · simp only [hs, ↓reduceIte, PowerSeries.coeff_mk]

/-- The `k × k` formal power series matrix `gesselMatrix k` with `(i, j)` entry
`besselEntry ((i : ℤ) - (j : ℤ))`. -/
noncomputable def gesselMatrix (k : ℕ) : Matrix (Fin k) (Fin k) (PowerSeries ℚ) :=
  Matrix.of fun i j : Fin k ↦ besselEntry ((i : ℤ) - (j : ℤ))

/-- Defining equation for `PermLIS.gesselMatrix`. -/
theorem gesselMatrix_def (k : ℕ) :
    gesselMatrix k = Matrix.of fun i j : Fin k ↦ besselEntry ((i : ℤ) - (j : ℤ)) := (rfl)

/-- Entry evaluation for `PermLIS.gesselMatrix`. -/
@[simp]
theorem gesselMatrix_apply (k : ℕ) (i j : Fin k) :
    gesselMatrix k i j = besselEntry ((i : ℤ) - (j : ℤ)) := by
  rw [gesselMatrix_def, Matrix.of_apply]

/-! ### Exponential Specialization on Symmetric Functions and Jacobi–Trudi -/

private def hCoeff (m : ℤ) : ℚ :=
  if 0 ≤ m then ((m.toNat).factorial : ℚ)⁻¹ else 0

private lemma hCoeff_nat (n : ℕ) : hCoeff n = (n.factorial : ℚ)⁻¹ := by
  simp [hCoeff]

private lemma hCoeff_neg {m : ℤ} (hm : m < 0) : hCoeff m = 0 := by
  simp [hCoeff, not_le.mpr hm]

private noncomputable def expEvalGen (r : ℕ) : ℚ :=
  ((r + 1).factorial : ℚ)⁻¹

private noncomputable def expEval : TauCeti.SymmetricFunction ℚ →ₐ[ℚ] ℚ :=
  (MvPolynomial.aeval expEvalGen).comp
    (TauCeti.SymmetricFunction.hsymmAlgEquiv ℚ).symm.toAlgHom

private noncomputable def stableHsymmInt (m : ℤ) : TauCeti.SymmetricFunction ℚ :=
  if 0 ≤ m then DirectSum.of _ m.toNat (TauCeti.stableHsymm ℚ m.toNat) else 0

private lemma expEval_of_stableHsymm (r : ℕ) :
    expEval (DirectSum.of _ r (TauCeti.stableHsymm ℚ r)) = (r.factorial : ℚ)⁻¹ := by
  rcases r with _ | r'
  · rw [TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, map_one,
      Nat.factorial_zero, Nat.cast_one, inv_one]
  · simp only [expEval, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X,
      expEvalGen]

private lemma expEval_stableHsymmInt (m : ℤ) :
    expEval (stableHsymmInt m) = hCoeff m := by
  rw [stableHsymmInt, hCoeff]
  split_ifs with hm
  · exact expEval_of_stableHsymm m.toNat
  · exact map_zero expEval

private lemma specialization_stableHsymmInt (d : ℕ) (m : ℤ) :
    TauCeti.SymmetricFunction.specialization ℚ d (stableHsymmInt m) =
      TauCeti.hsymmInt (Fin d) ℚ m := by
  rw [stableHsymmInt]
  split_ifs with hm
  · rw [TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableHsymm, TauCeti.hsymmInt_of_nonneg hm]
  · rw [map_zero, TauCeti.hsymmInt_of_neg (not_le.mp hm)]

private lemma partition_one_fin_parts (m : ℕ) :
    (1 : Equiv.Perm (Fin m)).partition.parts = (TauCeti.Nat.Partition.ones m).parts := by
  rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
    Finset.card_empty, Nat.sub_zero, Fintype.card_fin, zero_add, TauCeti.Nat.Partition.ones_parts]

private lemma conjClasses_mk_one (m : ℕ) :
    ConjClasses.mk (1 : Equiv.Perm (Fin m)) =
      TauCeti.partitionEquivConjClasses m (TauCeti.Nat.Partition.ones m) := by
  apply (TauCeti.partitionEquivConjClasses m).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, partition_one_fin_parts]

private lemma prod_map_inv_factorial (s : Multiset ℕ) :
    (s.map fun r ↦ (r.factorial : ℚ)⁻¹).prod = ((s.map Nat.factorial).prod : ℚ)⁻¹ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ih,
      Nat.cast_mul, mul_inv]

private lemma expEval_of_stableHsymmPart {m : ℕ} (ν : m.Partition) :
    expEval (DirectSum.of _ m (TauCeti.stableHsymmPart ℚ ν)) =
      ((ν.parts.map Nat.factorial).prod : ℚ)⁻¹ := by
  rw [TauCeti.SymmetricFunction.of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
  have hmap :
      (ν.parts.map (expEval ∘ fun r ↦ DirectSum.of _ r (TauCeti.stableHsymm ℚ r))) =
        ν.parts.map fun r ↦ (r.factorial : ℚ)⁻¹ :=
    Multiset.map_congr rfl fun r _ ↦ expEval_of_stableHsymm r
  rw [hmap]
  exact prod_map_inv_factorial ν.parts

private lemma inv_factorial_mul_hallInner_ones_hsymmPart {m : ℕ} (ν : m.Partition) :
    (m.factorial : ℚ)⁻¹ *
      TauCeti.stableHallInner ℚ m
        (TauCeti.stablePsumPartBases ℚ (TauCeti.Nat.Partition.ones m))
        (TauCeti.stableHsymmPart ℚ ν) =
      ((ν.parts.map Nat.factorial).prod : ℚ)⁻¹ := by
  rw [TauCeti.stableHallInner_stableHsymmPart_right,
    TauCeti.stableMsymmBasis_repr_apply (le_rfl : m ≤ m),
    TauCeti.msymmBasis_repr_apply]
  have hproj :
      (TauCeti.stableSymmetricProj ℚ m m
          (TauCeti.stablePsumPartBases ℚ (TauCeti.Nat.Partition.ones m)) :
          MvPolynomial (Fin m) ℚ) =
        MvPolynomial.psumPart (Fin m) ℚ (1 : Equiv.Perm (Fin m)).partition := by
    rw [TauCeti.coe_stableSymmetricProj_stablePsumPart_bases, MvPolynomial.psumPart,
      MvPolynomial.psumPart, partition_one_fin_parts]
  rw [hproj, TauCeti.partitionEquivSchurIndex_apply,
    TauCeti.coeff_partWeight_psumPart_partition (σ := Fin m) ℚ (1 : Equiv.Perm (Fin m)) ν
      (by simpa using ν.card_parts_le)]
  have hcard :
      Nat.card {q : Equiv.Perm (Fin m) ⧸ TauCeti.youngSubgroup ν //
          (1 : Equiv.Perm (Fin m)) • q = q} = (TauCeti.youngSubgroup ν).index := by
    have heq :
        {q : Equiv.Perm (Fin m) ⧸ TauCeti.youngSubgroup ν //
            (1 : Equiv.Perm (Fin m)) • q = q} ≃
          Equiv.Perm (Fin m) ⧸ TauCeti.youngSubgroup ν :=
      Equiv.subtypeUnivEquiv fun q ↦ one_smul _ q
    rw [Nat.card_congr heq]
    rfl
  rw [hcard]
  have hidx := TauCeti.youngSubgroup_index_mul ν
  have hfac_m : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_nu : ((ν.parts.map Nat.factorial).prod : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    apply Multiset.prod_ne_zero
    intro hmem
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hmem
    exact Nat.factorial_ne_zero a ha
  have hq :
      ((TauCeti.youngSubgroup ν).index : ℚ) * ((ν.parts.map Nat.factorial).prod : ℚ) =
        (m.factorial : ℚ) := by
    exact_mod_cast hidx
  calc
    (m.factorial : ℚ)⁻¹ * ((TauCeti.youngSubgroup ν).index : ℚ)
        = (m.factorial : ℚ)⁻¹ * ((TauCeti.youngSubgroup ν).index : ℚ) *
            (((ν.parts.map Nat.factorial).prod : ℚ) *
              ((ν.parts.map Nat.factorial).prod : ℚ)⁻¹) := by
          rw [mul_inv_cancel₀ hfac_nu, mul_one]
    _ = (m.factorial : ℚ)⁻¹ * (m.factorial : ℚ) *
          ((ν.parts.map Nat.factorial).prod : ℚ)⁻¹ := by
          rw [← mul_assoc, mul_assoc (m.factorial : ℚ)⁻¹, hq]
    _ = ((ν.parts.map Nat.factorial).prod : ℚ)⁻¹ := by
          rw [inv_mul_cancel₀ hfac_m, one_mul]

private lemma expEval_of_stableSchur {m : ℕ} (lam : m.Partition) :
    expEval (DirectSum.of _ m (TauCeti.stableSchur ℚ lam)) =
      (TauCeti.standardCount (ofPartition lam) : ℚ) / (m.factorial : ℚ) := by
  let L₁ : TauCeti.stableSymmetricSubmodule ℚ m →ₗ[ℚ] ℚ :=
    expEval.toLinearMap.comp
      (DirectSum.lof ℚ ℕ (fun n ↦ TauCeti.stableSymmetricSubmodule ℚ n) m)
  let L₂ : TauCeti.stableSymmetricSubmodule ℚ m →ₗ[ℚ] ℚ :=
    (m.factorial : ℚ)⁻¹ •
      TauCeti.stableHallInner ℚ m
        (TauCeti.stablePsumPartBases ℚ (TauCeti.Nat.Partition.ones m))
  have hL : L₁ = L₂ := (TauCeti.stableHsymmBasis ℚ m).ext fun ν ↦ by
    rw [TauCeti.stableHsymmBasis_apply]
    change expEval (DirectSum.of _ m (TauCeti.stableHsymmPart ℚ ν)) =
      (m.factorial : ℚ)⁻¹ *
        TauCeti.stableHallInner ℚ m
          (TauCeti.stablePsumPartBases ℚ (TauCeti.Nat.Partition.ones m))
          (TauCeti.stableHsymmPart ℚ ν)
    rw [expEval_of_stableHsymmPart, inv_factorial_mul_hallInner_ones_hsymmPart]
  have hval := LinearMap.congr_fun hL (TauCeti.stableSchur ℚ lam)
  change expEval (DirectSum.of _ m (TauCeti.stableSchur ℚ lam)) =
    (m.factorial : ℚ)⁻¹ *
      TauCeti.stableHallInner ℚ m
        (TauCeti.stablePsumPartBases ℚ (TauCeti.Nat.Partition.ones m))
        (TauCeti.stableSchur ℚ lam) at hval
  rw [hval, TauCeti.stableHallInner_stablePsumPart_stableSchur,
    TauCeti.spechtCharValue_eq_spechtChar lam _ (conjClasses_mk_one m),
    TauCeti.spechtChar_one, TauCeti.finrank_spechtModule, Int.cast_natCast]
  ring

private lemma det_hCoeff_jacobiTrudi (μ : YoungDiagram) {k : ℕ} (hμ : μ.colLen 0 ≤ k) :
    (Matrix.of fun i j : Fin k ↦
        hCoeff ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det =
      (TauCeti.standardCount μ : ℚ) / (μ.card.factorial : ℚ) := by
  have hsymm :
      DirectSum.of _ μ.card (TauCeti.stableSchur ℚ (TauCeti.shapePartition μ)) =
        (Matrix.of fun i j : Fin k ↦
          stableHsymmInt ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
    apply TauCeti.SymmetricFunction.ext_specialization
    intro d
    rw [TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableSchur, AlgHom.map_det]
    have hcard : (TauCeti.shapePartition μ).parts.card ≤ k := by
      rwa [← YoungDiagram.colLen_zero_ofPartition, TauCeti.ofPartition_shapePartition]
    rw [TauCeti.schurPoly_eq_det_hsymmInt (σ := Fin d) (R := ℚ)
        (TauCeti.shapePartition μ) hcard, TauCeti.ofPartition_shapePartition]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (specialization_stableHsymmInt d _).symm
  have happ := congrArg expEval hsymm
  rw [expEval_of_stableSchur, TauCeti.ofPartition_shapePartition, AlgHom.map_det] at happ
  have hmat :
      (Matrix.of fun i j : Fin k ↦ hCoeff ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))) =
        expEval.mapMatrix
          (Matrix.of fun i j : Fin k ↦
            stableHsymmInt ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (expEval_stableHsymmInt _).symm
  rw [hmat, ← happ]

/-! ### Order Embeddings and Young Diagrams -/

private lemma orderEmb_add_le {r K : ℕ} (f : Fin r ↪o Fin K) (d : ℕ) :
    ∀ (w : Fin r) (hwd : (w : ℕ) + d < r),
      (f w : ℕ) + d ≤ (f ⟨(w : ℕ) + d, hwd⟩ : ℕ) := by
  induction d with
  | zero => intro w _; simp
  | succ d ih =>
    intro w hwd
    have h1 := ih w (by omega)
    have hlt : (⟨(w : ℕ) + d, by omega⟩ : Fin r) < ⟨(w : ℕ) + (d + 1), hwd⟩ := by
      simp [Fin.lt_def]
    have h2 : (f ⟨(w : ℕ) + d, by omega⟩ : ℕ) < (f ⟨(w : ℕ) + (d + 1), hwd⟩ : ℕ) :=
      f.strictMono hlt
    omega

private lemma orderEmb_val_ge {r K : ℕ} (f : Fin r ↪o Fin K) (u : Fin r) :
    (u : ℕ) ≤ (f u : ℕ) := by
  have h0 := orderEmb_add_le f (u : ℕ) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt⟩
    (by simp [u.isLt])
  have hueq : (⟨0 + (u : ℕ), by simp [u.isLt]⟩ : Fin r) = u := by ext; simp
  rw [hueq] at h0
  omega

private def embToDiagram {n k : ℕ} (e : Fin k ↪o Fin (n + k)) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun j : Fin k ↦ (e (Fin.revPerm j) : ℕ) - (Fin.revPerm j : ℕ))
    (by
      intro a b hab
      dsimp only
      set u := Fin.revPerm b
      set v := Fin.revPerm a
      have huv : (u : ℕ) ≤ (v : ℕ) := by
        simp only [u, v, Fin.revPerm_apply, Fin.val_rev]
        have ha := a.isLt
        have hb := b.isLt
        have hab' : (a : ℕ) ≤ (b : ℕ) := hab
        omega
      have hdiff : (u : ℕ) + ((v : ℕ) - (u : ℕ)) < k := by
        have hv := v.isLt
        omega
      have hge := orderEmb_add_le e ((v : ℕ) - (u : ℕ)) u hdiff
      have hveq : (⟨(u : ℕ) + ((v : ℕ) - (u : ℕ)), hdiff⟩ : Fin k) = v := by
        ext; dsimp only; omega
      rw [hveq] at hge
      have hue := orderEmb_val_ge e u
      omega)

private lemma rowLen_embToDiagram {n k : ℕ} (e : Fin k ↪o Fin (n + k)) (j : Fin k) :
    (embToDiagram e).rowLen j = (e (Fin.revPerm j) : ℕ) - (Fin.revPerm j : ℕ) :=
  YoungDiagram.rowLen_ofRowLensFin _ _ j

private lemma colLen_zero_embToDiagram_le {n k : ℕ} (e : Fin k ↪o Fin (n + k)) :
    (embToDiagram e).colLen 0 ≤ k :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private lemma rowLen_zero_ofPartition_le_card {n : ℕ} (lam : n.Partition) :
    (ofPartition lam).rowLen 0 ≤ n := by
  have hle : (ofPartition lam).rowLen 0 ≤ (ofPartition lam).card := by
    have hsub : {0} ×ˢ Finset.range ((ofPartition lam).rowLen 0) ⊆ (ofPartition lam).cells := by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hij
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hij.1]
      exact hij.2
    simpa [YoungDiagram.card] using Finset.card_le_card hsub
  rwa [YoungDiagram.card_ofPartition] at hle

private noncomputable def partitionToEmb {n k : ℕ}
    (lam : {lam : n.Partition // lam.parts.card ≤ k}) : Fin k ↪o Fin (n + k) :=
  OrderEmbedding.ofStrictMono
    (fun u ↦
      ⟨(ofPartition lam.1).rowLen (Fin.revPerm u) + (u : ℕ), by
        have h0 : (ofPartition lam.1).rowLen (Fin.revPerm u) ≤ (ofPartition lam.1).rowLen 0 :=
          (ofPartition lam.1).rowLen_anti 0 _ (Nat.zero_le _)
        have h1 : (ofPartition lam.1).rowLen 0 ≤ n := rowLen_zero_ofPartition_le_card lam.1
        have hu := u.isLt
        omega⟩)
    (fun u v huv ↦ by
      simp only [Fin.lt_def]
      have hrev : (Fin.revPerm v : ℕ) ≤ (Fin.revPerm u : ℕ) := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have hu := u.isLt
        have hv := v.isLt
        have huv' : (u : ℕ) < (v : ℕ) := huv
        omega
      have hrow := (ofPartition lam.1).rowLen_anti _ _ hrev
      have huv' : (u : ℕ) < (v : ℕ) := huv
      omega)

private lemma partitionToEmb_val {n k : ℕ} (lam : {lam : n.Partition // lam.parts.card ≤ k})
    (u : Fin k) :
    (partitionToEmb lam u : ℕ) = (ofPartition lam.1).rowLen (Fin.revPerm u) + (u : ℕ) := rfl

private lemma embToDiagram_partitionToEmb {n k : ℕ}
    (lam : {lam : n.Partition // lam.parts.card ≤ k}) :
    embToDiagram (partitionToEmb lam) = ofPartition lam.1 := by
  apply YoungDiagram.rowLen_injective
  ext i
  by_cases hi : i < k
  · have h1 := rowLen_embToDiagram (partitionToEmb lam) ⟨i, hi⟩
    rw [partitionToEmb_val,
      show Fin.revPerm (Fin.revPerm (⟨i, hi⟩ : Fin k)) = ⟨i, hi⟩ from by simp] at h1
    simpa only [Nat.add_sub_cancel] using h1
  · have hk1 : (embToDiagram (partitionToEmb lam)).colLen 0 ≤ i :=
      (colLen_zero_embToDiagram_le _).trans (Nat.not_lt.mp hi)
    have hk2 : (ofPartition lam.1).colLen 0 ≤ i := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact lam.2.trans (Nat.not_lt.mp hi)
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hk1,
      YoungDiagram.rowLen_eq_zero_of_colLen_le hk2]

private noncomputable def embToDiagramEquiv (n k : ℕ) :
    {e : Fin k ↪o Fin (n + k) // (embToDiagram e).card = n} ≃
      {lam : n.Partition // lam.parts.card ≤ k} where
  toFun e :=
    ⟨(embToDiagram e.1).toPartition e.2, by
      rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
      exact colLen_zero_embToDiagram_le e.1⟩
  invFun lam :=
    ⟨partitionToEmb lam, by rw [embToDiagram_partitionToEmb, YoungDiagram.card_ofPartition]⟩
  left_inv e := by
    apply Subtype.ext
    ext u
    dsimp only
    rw [partitionToEmb_val, YoungDiagram.ofPartition_toPartition, rowLen_embToDiagram,
      show Fin.revPerm (Fin.revPerm u) = u from by simp]
    exact Nat.sub_add_cancel (orderEmb_val_ge e.1 u)
  right_inv lam := by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    rw [YoungDiagram.toPartition_parts, embToDiagram_partitionToEmb,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    exact Multiset.sort_eq lam.1.parts (· ≥ ·)

private lemma embToDiagramEquiv_diagram {n k : ℕ}
    (e : {e : Fin k ↪o Fin (n + k) // (embToDiagram e).card = n}) :
    ofPartition (embToDiagramEquiv n k e).1 = embToDiagram e.1 :=
  YoungDiagram.ofPartition_toPartition e.2

/-! ### Truncated Cauchy–Binet Factorization for `gesselMatrix` -/

private lemma coeff_prod_eq_of_coeff_le {ι R : Type*} [CommRing R] {s : Finset ι}
    {f g : ι → PowerSeries R} {n : ℕ}
    (h : ∀ i ∈ s, ∀ p ≤ n, PowerSeries.coeff p (f i) = PowerSeries.coeff p (g i)) :
    ∀ p ≤ n, PowerSeries.coeff p (∏ i ∈ s, f i) = PowerSeries.coeff p (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro p _; simp
  | insert a s ha ih =>
    intro p hp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv' := Finset.mem_antidiagonal.mp huv
    rw [h a (Finset.mem_insert_self a s) uv.1 (by omega),
      ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) uv.2 (by omega)]

private lemma coeff_det_eq_of_coeff_le {k : ℕ} {R : Type*} [CommRing R]
    {M N : Matrix (Fin k) (Fin k) (PowerSeries R)} {n : ℕ}
    (h : ∀ i j : Fin k, ∀ p ≤ n, PowerSeries.coeff p (M i j) = PowerSeries.coeff p (N i j)) :
    PowerSeries.coeff n M.det = PowerSeries.coeff n N.det := by
  rw [Matrix.det_apply', Matrix.det_apply', map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign (x : PowerSeries R) :
      ((Equiv.Perm.sign σ : ℤ) : PowerSeries R) * x =
        PowerSeries.C ((Equiv.Perm.sign σ : ℤ) : R) * x := by
    rw [map_intCast]
  rw [hsign, hsign, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  exact coeff_prod_eq_of_coeff_le (fun i _ p hp ↦ h (σ i) i p hp) n le_rfl

private noncomputable def gesselLeftMat (n k : ℕ) : Matrix (Fin k) (Fin (n + k)) ℚ :=
  Matrix.of fun i c ↦ hCoeff ((c : ℤ) - (i : ℤ))

private noncomputable def gesselRightMat (n k : ℕ) :
    Matrix (Fin (n + k)) (Fin k) (PowerSeries ℚ) :=
  Matrix.of fun c j ↦
    if (j : ℕ) ≤ (c : ℕ) then
      PowerSeries.C (hCoeff ((c : ℤ) - (j : ℤ))) * PowerSeries.X ^ ((c : ℕ) - (j : ℕ))
    else 0

private lemma coeff_gessel_eq_coeff_mul (n k : ℕ) (i j : Fin k) {p : ℕ} (hp : p ≤ n) :
    PowerSeries.coeff p (gesselMatrix k i j) =
      PowerSeries.coeff p
        (((gesselLeftMat n k).map (PowerSeries.C : ℚ →+* PowerSeries ℚ) *
          gesselRightMat n k) i j) := by
  rw [Matrix.mul_apply, map_sum, gesselMatrix_apply, coeff_besselEntry]
  have hpc : p + (j : ℕ) < n + k := by
    have hj := j.isLt
    omega
  let c₀ : Fin (n + k) := ⟨p + (j : ℕ), hpc⟩
  rw [Finset.sum_eq_single c₀]
  · simp only [Matrix.map_apply, gesselLeftMat, gesselRightMat, Matrix.of_apply, c₀]
    have hjc : (j : ℕ) ≤ p + (j : ℕ) := Nat.le_add_left _ _
    rw [ite_eq_left hjc, Nat.add_sub_cancel]
    have hsub_j : (((p + (j : ℕ) : ℕ) : ℤ) - (j : ℤ)) = (p : ℤ) := by omega
    have hcoeff :
        PowerSeries.coeff p
          (PowerSeries.C (hCoeff (((p + (j : ℕ) : ℕ) : ℤ) - (i : ℤ))) *
            (PowerSeries.C (hCoeff (((p + (j : ℕ) : ℕ) : ℤ) - (j : ℤ))) *
              PowerSeries.X ^ p)) =
          hCoeff (((p + (j : ℕ) : ℕ) : ℤ) - (i : ℤ)) * hCoeff (p : ℤ) := by
      rw [← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl, hsub_j]
    rw [hcoeff, hCoeff_nat]
    have hsub : (((p + (j : ℕ) : ℕ) : ℤ) - (i : ℤ)) = (p : ℤ) - ((i : ℤ) - (j : ℤ)) := by
      push_cast; ring
    rw [hsub]
    by_cases hs : 0 ≤ (i : ℤ) - (j : ℤ)
    · simp only [hs, ↓reduceIte]
      by_cases hsp : ((i : ℤ) - (j : ℤ)).toNat ≤ p
      · have hnn : 0 ≤ (p : ℤ) - ((i : ℤ) - (j : ℤ)) := by
          have : (((i : ℤ) - (j : ℤ)).toNat : ℤ) = (i : ℤ) - (j : ℤ) := Int.toNat_of_nonneg hs
          omega
        have hnat : ((p : ℤ) - ((i : ℤ) - (j : ℤ))).toNat = p - ((i : ℤ) - (j : ℤ)).toNat := by
          have : (((i : ℤ) - (j : ℤ)).toNat : ℤ) = (i : ℤ) - (j : ℤ) := Int.toNat_of_nonneg hs
          omega
        simp only [hsp, ↓reduceIte, hCoeff, hnn, hnat, Nat.cast_mul, mul_inv]
      · have hneg : (p : ℤ) - ((i : ℤ) - (j : ℤ)) < 0 := by
          have : (((i : ℤ) - (j : ℤ)).toNat : ℤ) = (i : ℤ) - (j : ℤ) := Int.toNat_of_nonneg hs
          omega
        simp only [hsp, ↓reduceIte, hCoeff_neg hneg, zero_mul]
    · have hlt : (i : ℤ) - (j : ℤ) < 0 := not_le.mp hs
      have hnn : 0 ≤ (p : ℤ) - ((i : ℤ) - (j : ℤ)) := by omega
      have hnat :
          ((p : ℤ) - ((i : ℤ) - (j : ℤ))).toNat = p + (-((i : ℤ) - (j : ℤ))).toNat := by
        have : ((-((i : ℤ) - (j : ℤ))).toNat : ℤ) = -((i : ℤ) - (j : ℤ)) :=
          Int.toNat_of_nonneg (by omega)
        omega
      simp only [hs, ↓reduceIte, hCoeff, hnn, hnat, Nat.cast_mul, mul_inv, mul_comm]
  · intro c _ hne
    simp only [Matrix.map_apply, gesselLeftMat, gesselRightMat, Matrix.of_apply]
    split_ifs with hjc
    · rw [← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
      intro hcp
      apply hne
      ext
      dsimp only [c₀]
      omega
    · simp
  · intro hc₀
    exact absurd (Finset.mem_univ c₀) hc₀

private lemma det_gesselLeftMat_submatrix {n k : ℕ} (e : Fin k ↪o Fin (n + k)) :
    ((gesselLeftMat n k).submatrix id e).det =
      (TauCeti.standardCount (embToDiagram e) : ℚ) /
        ((embToDiagram e).card.factorial : ℚ) := by
  rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := k)) ((gesselLeftMat n k).submatrix id e),
    ← Matrix.det_transpose]
  have hmat :
      Matrix.transpose
          (((gesselLeftMat n k).submatrix id e).submatrix (Fin.revPerm (n := k))
            (Fin.revPerm (n := k))) =
        Matrix.of fun a j : Fin k ↦
          hCoeff (((embToDiagram e).rowLen a : ℤ) - (a : ℕ) + (j : ℕ)) := by
    ext a j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, gesselLeftMat,
      Matrix.of_apply, rowLen_embToDiagram]
    congr 1
    have hge := orderEmb_val_ge e (Fin.revPerm a)
    have ha := a.isLt
    have hj := j.isLt
    have hrev_a : (Fin.revPerm a : ℕ) = k - 1 - (a : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    have hrev_j : (Fin.revPerm j : ℕ) = k - 1 - (j : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [Nat.cast_sub hge, hrev_a, hrev_j]
    omega
  rw [hmat]
  exact det_hCoeff_jacobiTrudi (embToDiagram e) (colLen_zero_embToDiagram_le e)

private lemma det_gesselRightMat_submatrix {n k : ℕ} (e : Fin k ↪o Fin (n + k)) :
    ((gesselRightMat n k).submatrix e id).det =
      PowerSeries.C
          ((TauCeti.standardCount (embToDiagram e) : ℚ) /
            ((embToDiagram e).card.factorial : ℚ)) *
        PowerSeries.X ^ (embToDiagram e).card := by
  let μ := embToDiagram e
  have hμ : μ.colLen 0 ≤ k := colLen_zero_embToDiagram_le e
  let M₀ : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun a j : Fin k ↦ (μ.rowLen a : ℤ) - (a : ℕ) + (j : ℕ)
  rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := k))
    ((gesselRightMat n k).submatrix e id)]
  have hmat :
      ((gesselRightMat n k).submatrix e id).submatrix (Fin.revPerm (n := k))
          (Fin.revPerm (n := k)) =
        Matrix.of fun a j : Fin k ↦
          if 0 ≤ M₀ a j then
            PowerSeries.C (hCoeff (M₀ a j)) * PowerSeries.X ^ (M₀ a j).toNat
          else 0 := by
    ext a j
    simp only [Matrix.submatrix_apply, id_eq, gesselRightMat, Matrix.of_apply, M₀, μ,
      rowLen_embToDiagram]
    have hge := orderEmb_val_ge e (Fin.revPerm a)
    have ha := a.isLt
    have hj := j.isLt
    have hrev_a : (Fin.revPerm a : ℕ) = k - 1 - (a : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    have hrev_j : (Fin.revPerm j : ℕ) = k - 1 - (j : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    have hint :
        ((e (Fin.revPerm a) : ℕ) : ℤ) - (Fin.revPerm j : ℕ) =
          (((e (Fin.revPerm a) : ℕ) - (Fin.revPerm a : ℕ) : ℕ) : ℤ) - (a : ℕ) + (j : ℕ) := by
      rw [Nat.cast_sub hge, hrev_a, hrev_j]; omega
    rw [← hint]
    by_cases hle : (Fin.revPerm j : ℕ) ≤ (e (Fin.revPerm a) : ℕ)
    · have hnn : 0 ≤ ((e (Fin.revPerm a) : ℕ) : ℤ) - (Fin.revPerm j : ℕ) := by omega
      have hnat :
          (((e (Fin.revPerm a) : ℕ) : ℤ) - (Fin.revPerm j : ℕ)).toNat =
            (e (Fin.revPerm a) : ℕ) - (Fin.revPerm j : ℕ) := by omega
      simp only [hle, hnn, hnat, ↓reduceIte]
    · have hnn : ¬ 0 ≤ ((e (Fin.revPerm a) : ℕ) : ℤ) - (Fin.revPerm j : ℕ) := by omega
      simp only [hle, hnn, ↓reduceIte]
  rw [hmat, Matrix.det_apply', (det_hCoeff_jacobiTrudi μ hμ).symm, Matrix.det_apply',
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [map_mul, map_intCast, Matrix.of_apply, mul_assoc]
  congr 1
  by_cases hneg : ∃ i : Fin k, M₀ (σ i) i < 0
  · obtain ⟨i₀, hi₀⟩ := hneg
    have hlhs :
        (∏ i : Fin k,
          if 0 ≤ M₀ (σ i) i then
            PowerSeries.C (hCoeff (M₀ (σ i) i)) * PowerSeries.X ^ (M₀ (σ i) i).toNat
          else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le.mpr hi₀))
    have hprod0 : (∏ i : Fin k, hCoeff (M₀ (σ i) i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (hCoeff_neg hi₀)
    have hprod_rhs : (∏ i : Fin k, hCoeff ((μ.rowLen (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ))) = 0 :=
      hprod0
    rw [hlhs, hprod_rhs, map_zero, zero_mul]
  · push Not at hneg
    have hprod_ps :
        (∏ i : Fin k,
          if 0 ≤ M₀ (σ i) i then
            PowerSeries.C (hCoeff (M₀ (σ i) i)) * PowerSeries.X ^ (M₀ (σ i) i).toNat
          else 0) =
          PowerSeries.C (∏ i : Fin k, hCoeff (M₀ (σ i) i)) *
            PowerSeries.X ^ (∑ i : Fin k, (M₀ (σ i) i).toNat) := by
      have hite :
          (∏ i : Fin k,
            if 0 ≤ M₀ (σ i) i then
              PowerSeries.C (hCoeff (M₀ (σ i) i)) * PowerSeries.X ^ (M₀ (σ i) i).toNat
            else 0) =
            ∏ i : Fin k,
              (PowerSeries.C (hCoeff (M₀ (σ i) i)) * PowerSeries.X ^ (M₀ (σ i) i).toNat) :=
        Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hneg i)
      rw [hite, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
    have hdeg_z : ((∑ i : Fin k, (M₀ (σ i) i).toNat : ℕ) : ℤ) = (μ.card : ℤ) := by
      push_cast
      have hterm :
          (∑ i : Fin k, ((M₀ (σ i) i).toNat : ℤ)) = ∑ i : Fin k, M₀ (σ i) i :=
        Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hneg i)
      rw [hterm]
      simp only [M₀, Matrix.of_apply]
      calc
        ∑ i : Fin k, ((μ.rowLen (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ))
            = (∑ i : Fin k, (μ.rowLen (σ i) : ℤ)) - (∑ i : Fin k, ((σ i : ℕ) : ℤ)) +
                (∑ i : Fin k, ((i : ℕ) : ℤ)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ i : Fin k, (μ.rowLen i : ℤ) := by
              rw [Equiv.sum_comp σ (fun i : Fin k ↦ (μ.rowLen i : ℤ)),
                Equiv.sum_comp σ (fun i : Fin k ↦ ((i : ℕ) : ℤ)), sub_add_cancel]
        _ = (μ.card : ℤ) := by
              exact_mod_cast (Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i) k).trans
                (YoungDiagram.card_eq_sum_range_rowLen μ hμ).symm
    have hdeg : ∑ i : Fin k, (M₀ (σ i) i).toNat = μ.card := Int.ofNat.inj hdeg_z
    rw [hprod_ps, hdeg]
    rfl

private lemma lisLeCount_eq_sum_rowLen_le (n k : ℕ) :
    lisLeCount n k =
      ∑ lam : {lam : n.Partition // (ofPartition lam).rowLen 0 ≤ k},
        TauCeti.standardCount (ofPartition lam.1) ^ 2 := by
  classical
  have hle :
      lisLeCount n k = ∑ k' ∈ Finset.Iic k, lisRawCount n k' := by
    rw [lisLeCount_def, Fintype.card_subtype]
    have hpart :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ lis σ ≤ k) =
          (Finset.Iic k).biUnion fun k' ↦ Finset.univ.filter fun σ ↦ lis σ = k' := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Iic]
      exact ⟨fun h ↦ ⟨lis σ, h, rfl⟩, fun ⟨k', hk', hσ⟩ ↦ hσ ▸ hk'⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [lisRawCount_def, Fintype.card_subtype]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (h1.symm.trans h2)
  rw [hle]
  simp_rw [lisRawCount_eq_sum_standardCount_sq]
  symm
  let S := Finset.univ.filter fun lam : n.Partition ↦ (ofPartition lam).rowLen 0 ≤ k
  have hsub :
      (∑ lam : {lam : n.Partition // (ofPartition lam).rowLen 0 ≤ k},
          TauCeti.standardCount (ofPartition lam.1) ^ 2) =
        ∑ lam ∈ S, TauCeti.standardCount (ofPartition lam) ^ 2 := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun lam ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]) _ _ fun _ ↦ rfl
  rw [hsub]
  have hfib :=
    Finset.sum_fiberwise_of_maps_to
      (s := S)
      (t := Finset.Iic k)
      (g := fun lam : n.Partition ↦ (ofPartition lam).rowLen 0)
      (fun lam hlam ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hlam).2)
      (fun lam ↦ TauCeti.standardCount (ofPartition lam) ^ 2)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  congr 1
  ext lam
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact Finset.mem_Iic.mp hk'

/-- **Gessel's determinantal identity (formal power series coefficients)**: for all `n, k : ℕ`,
the coefficient of $x^n$ in $\det(M_k)$ equals `lisLeCount n k / (n!)²`. -/
theorem coeff_det_gesselMatrix (n k : ℕ) :
    PowerSeries.coeff n (gesselMatrix k).det =
      (lisLeCount n k : ℚ) / ((n.factorial : ℚ) ^ 2) := by
  have hdet :
      PowerSeries.coeff n (gesselMatrix k).det =
        PowerSeries.coeff n
          (((gesselLeftMat n k).map (PowerSeries.C : ℚ →+* PowerSeries ℚ) *
            gesselRightMat n k).det) :=
    coeff_det_eq_of_coeff_le fun i j p hp ↦ coeff_gessel_eq_coeff_mul n k i j hp
  rw [hdet, Matrix.det_mul_eq_sum_fin_orderEmb, map_sum]
  have hterm (e : Fin k ↪o Fin (n + k)) :
      PowerSeries.coeff n
          ((((gesselLeftMat n k).map (PowerSeries.C : ℚ →+* PowerSeries ℚ)).submatrix id e).det *
            ((gesselRightMat n k).submatrix e id).det) =
        if (embToDiagram e).card = n then
          (TauCeti.standardCount (embToDiagram e) : ℚ) ^ 2 / ((n.factorial : ℚ) ^ 2)
        else 0 := by
    have hsub :
        ((gesselLeftMat n k).map (PowerSeries.C : ℚ →+* PowerSeries ℚ)).submatrix id e =
          (PowerSeries.C : ℚ →+* PowerSeries ℚ).mapMatrix ((gesselLeftMat n k).submatrix id e) :=
      rfl
    rw [hsub, ← RingHom.map_det, det_gesselLeftMat_submatrix, det_gesselRightMat_submatrix,
      ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
    by_cases hcard : (embToDiagram e).card = n
    · rw [ite_eq_left hcard.symm, ite_eq_left hcard]
      have hfac : ((embToDiagram e).card.factorial : ℚ) = (n.factorial : ℚ) := by rw [hcard]
      rw [hfac]
      ring
    · rw [ite_eq_right (Ne.symm hcard), ite_eq_right hcard]
  simp_rw [hterm]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun e : Fin k ↪o Fin (n + k) ↦ (embToDiagram e).card = n)]
  have hzero :
      (∑ e : {e : Fin k ↪o Fin (n + k) // ¬ (embToDiagram e).card = n},
        if (embToDiagram e.1).card = n then
          (TauCeti.standardCount (embToDiagram e.1) : ℚ) ^ 2 / ((n.factorial : ℚ) ^ 2)
        else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ ite_eq_right e.2
  rw [hzero, add_zero]
  have hpos :
      (∑ e : {e : Fin k ↪o Fin (n + k) // (embToDiagram e).card = n},
        if (embToDiagram e.1).card = n then
          (TauCeti.standardCount (embToDiagram e.1) : ℚ) ^ 2 / ((n.factorial : ℚ) ^ 2)
        else 0) =
        (∑ e : {e : Fin k ↪o Fin (n + k) // (embToDiagram e).card = n},
          (TauCeti.standardCount (embToDiagram e.1) : ℚ) ^ 2) / ((n.factorial : ℚ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ite_eq_left e.2
  rw [hpos]
  congr 1
  have hsum1 :
      (∑ e : {e : Fin k ↪o Fin (n + k) // (embToDiagram e).card = n},
          (TauCeti.standardCount (embToDiagram e.1) : ℚ) ^ 2) =
        ∑ lam : {lam : n.Partition // lam.parts.card ≤ k},
          (TauCeti.standardCount (ofPartition lam.1) : ℚ) ^ 2 := by
    refine Fintype.sum_equiv (embToDiagramEquiv n k) _ _ fun e ↦ ?_
    rw [embToDiagramEquiv_diagram]
  let conjEquiv :
      {lam : n.Partition // lam.parts.card ≤ k} ≃
        {mu : n.Partition // (ofPartition mu).rowLen 0 ≤ k} :=
    { toFun := fun lam ↦ ⟨lam.1.conjugate, by
        rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
          YoungDiagram.colLen_zero_ofPartition]
        exact lam.2⟩
      invFun := fun mu ↦ ⟨mu.1.conjugate, by
        rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
          YoungDiagram.colLen_transpose]
        exact mu.2⟩
      left_inv := fun lam ↦ Subtype.ext (Nat.Partition.conjugate_conjugate lam.1)
      right_inv := fun mu ↦ Subtype.ext (Nat.Partition.conjugate_conjugate mu.1) }
  have hsum2 :
      (∑ lam : {lam : n.Partition // lam.parts.card ≤ k},
          (TauCeti.standardCount (ofPartition lam.1) : ℚ) ^ 2) =
        ∑ mu : {mu : n.Partition // (ofPartition mu).rowLen 0 ≤ k},
          (TauCeti.standardCount (ofPartition mu.1) : ℚ) ^ 2 := by
    refine Fintype.sum_equiv conjEquiv _ _ fun lam ↦ ?_
    change (TauCeti.standardCount (ofPartition lam.1) : ℚ) ^ 2 =
      (TauCeti.standardCount (ofPartition lam.1.conjugate) : ℚ) ^ 2
    rw [YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose]
  rw [hsum1, hsum2, lisLeCount_eq_sum_rowLen_le]
  push_cast
  rfl

/-- **Gessel's determinantal identity (`PowerSeries ℚ`)**:
$\sum_{n \ge 0} \mathrm{lisLeCount}(n, k) \frac{x^n}{(n!)^2} = \det(M_k)$. -/
theorem det_gesselMatrix_eq_mk_lisLeCount (k : ℕ) :
    (gesselMatrix k).det =
      PowerSeries.mk fun n ↦ (lisLeCount n k : ℚ) / ((n.factorial : ℚ) ^ 2) := by
  ext n
  rw [coeff_det_gesselMatrix, PowerSeries.coeff_mk]

/-- **Repaired Gessel determinant identity for $u_k(n)$ (`PowerSeries ℚ`)**:
$\det(M_k) = 1 + \sum_{n \ge 0} u_k(n) \frac{x^n}{(n!)^2}$. -/
theorem det_gesselMatrix_eq_one_add_mk_uCount (k : ℕ) :
    (gesselMatrix k).det =
      1 + PowerSeries.mk fun n ↦ (uCount k n : ℚ) / ((n.factorial : ℚ) ^ 2) := by
  ext n
  rw [coeff_det_gesselMatrix, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk,
    lisLeCount_eq_lisRawCount_zero_add]
  rcases n with _ | n'
  · norm_num
  · simp

/-- Explicit constant-term counterexample (`n = 0`): under $a_{0,i} = 0$ ($i \ge 1$),
$u_k(0) = 0$ whereas the constant term of $\det(M_k)$ is $1$. -/
theorem coeff_zero_det_gesselMatrix_ne_uCount (k : ℕ) :
    (uCount k 0 : ℚ) / ((Nat.factorial 0 : ℚ) ^ 2) ≠
      PowerSeries.coeff 0 (gesselMatrix k).det := by
  have hu : uCount k 0 = 0 := by
    rw [uCount_def]
    exact Finset.sum_eq_zero fun i hi ↦
      lisCount_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hi).1; omega)
  rw [coeff_det_gesselMatrix, lisLeCount_zero, hu]
  norm_num

/-! ### Analytic Bessel Determinant Identity on `ℝ` -/

/-- The real power series corresponding to `besselEntry s` under `ℚ ↪ ℝ`. -/
noncomputable def besselEntryReal (s : ℤ) : PowerSeries ℝ :=
  PowerSeries.map (Rat.castHom ℝ) (besselEntry s)

/-- Defining equation for `PermLIS.besselEntryReal`. -/
theorem besselEntryReal_def (s : ℤ) :
    besselEntryReal s = PowerSeries.map (Rat.castHom ℝ) (besselEntry s) := (rfl)

/-- The `k × k` real matrix obtained by evaluating the entire power series `besselEntryReal` at `x`
(agreeing with $x^{(i-j)/2} I_{i-j}(2\sqrt{x})$ for all $x > 0$ and analytically extending across
$x \le 0$). -/
noncomputable def gesselRealMatrix (k : ℕ) (x : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦ (besselEntryReal ((i : ℤ) - (j : ℤ))).evalAt x

/-- Defining equation for `PermLIS.gesselRealMatrix`. -/
theorem gesselRealMatrix_def (k : ℕ) (x : ℝ) :
    gesselRealMatrix k x =
      Matrix.of fun i j : Fin k ↦ (besselEntryReal ((i : ℤ) - (j : ℤ))).evalAt x := (rfl)

private lemma isEntire_mk_inv_factorial_mul (a : ℕ) :
    (PowerSeries.mk fun m : ℕ ↦ ((m.factorial * (m + a).factorial : ℕ) : ℝ)⁻¹).IsEntire := by
  rw [PowerSeries.isEntire_iff]
  intro r
  rw [← PowerSeries.isRestricted_abs_iff, PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial |r|).tendsto_atTop_zero
  rw [PowerSeries.coeff_mk, Real.norm_of_nonneg (by positivity), Nat.cast_mul, mul_inv]
  have hle : (((m + a).factorial : ℝ)⁻¹) ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast Nat.factorial_pos (m + a)
  calc
    (m.factorial : ℝ)⁻¹ * ((m + a).factorial : ℝ)⁻¹ * |r| ^ m
        ≤ (m.factorial : ℝ)⁻¹ * 1 * |r| ^ m := by gcongr
    _ = |r| ^ m / (m.factorial : ℝ) := by ring

private lemma besselEntryReal_eq (s : ℤ) :
    besselEntryReal s =
      if 0 ≤ s then
        PowerSeries.X ^ s.toNat *
          PowerSeries.mk fun m : ℕ ↦ ((m.factorial * (m + s.toNat).factorial : ℕ) : ℝ)⁻¹
      else
        PowerSeries.mk fun m : ℕ ↦ ((m.factorial * (m + (-s).toNat).factorial : ℕ) : ℝ)⁻¹ := by
  ext m
  rw [besselEntryReal_def, PowerSeries.coeff_map, eq_ratCast, coeff_besselEntry]
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte, PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hm]
      push_cast
      rfl
    · simp
  · simp only [hs, ↓reduceIte, PowerSeries.coeff_mk]
    push_cast
    rfl

private lemma isEntire_besselEntryReal (s : ℤ) : (besselEntryReal s).IsEntire := by
  rw [besselEntryReal_eq]
  split_ifs with hs
  · exact (PowerSeries.isEntire_X.pow s.toNat).mul (isEntire_mk_inv_factorial_mul s.toNat)
  · exact isEntire_mk_inv_factorial_mul (-s).toNat

/-- Series evaluation of `besselEntryReal s` at every `x : ℝ`. -/
theorem besselEntryReal_evalAt_eq_tsum (s : ℤ) (x : ℝ) :
    (besselEntryReal s).evalAt x =
      if 0 ≤ s then
        x ^ s.toNat * ∑' m : ℕ, x ^ m / ((m.factorial * (m + s.toNat).factorial : ℕ) : ℝ)
      else
        ∑' m : ℕ, x ^ m / ((m.factorial * (m + (-s).toNat).factorial : ℕ) : ℝ) := by
  rw [besselEntryReal_eq]
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    have hf := isEntire_mk_inv_factorial_mul s.toNat
    have hp : (PowerSeries.X ^ s.toNat : PowerSeries ℝ).IsEntire :=
      PowerSeries.isEntire_X.pow s.toNat
    rw [hp.evalAt_mul (A := ℝ) hf, PowerSeries.isEntire_X.evalAt_pow s.toNat, PowerSeries.evalAt_X]
    congr 1
    rw [← (hf.hasSum_evalAt x).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [PowerSeries.coeff_mk, smul_eq_mul, div_eq_inv_mul]
  · simp only [hs, ↓reduceIte]
    have hf := isEntire_mk_inv_factorial_mul (-s).toNat
    rw [← (hf.hasSum_evalAt x).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [PowerSeries.coeff_mk, smul_eq_mul, div_eq_inv_mul]

private lemma besselEntryReal_evalAt_natCast (a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (besselEntryReal a).evalAt x =
      x ^ ((a : ℝ) / 2) * Real.besselI a (2 * Real.sqrt x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [besselEntryReal_evalAt_eq_tsum, ite_eq_left (Int.natCast_nonneg a), Int.toNat_natCast]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have ht : (∑' m : ℕ, (0 : ℝ) ^ m / ((m.factorial * (m + 0).factorial : ℕ) : ℝ)) = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro m hm
          simp [zero_pow hm]
      rw [ht]
      simp
    · rw [zero_pow ha.ne', zero_mul, Real.sqrt_zero, mul_zero,
        Real.zero_rpow (by positivity : (a : ℝ) / 2 ≠ 0), zero_mul]
  · rw [besselEntryReal_evalAt_eq_tsum, ite_eq_left (Int.natCast_nonneg a), Int.toNat_natCast]
    have hsum := (Real.hasSum_besselI_natCast a (2 * Real.sqrt x)).mul_left (x ^ ((a : ℝ) / 2))
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hpow : x ^ ((a : ℝ) / 2) * Real.sqrt x ^ a = x ^ a := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) a, ← Real.rpow_mul hx,
        one_div_mul_eq_div, ← Real.rpow_add hx_pos,
        show (a : ℝ) / 2 + (a : ℝ) / 2 = a by ring, Real.rpow_natCast]
    have hterm :
        (fun m : ℕ ↦
          x ^ ((a : ℝ) / 2) * ((2 * Real.sqrt x / 2) ^ (2 * m + a) /
            (m.factorial * (m + a).factorial : ℝ))) =
          fun m : ℕ ↦ x ^ a * (x ^ m / ((m.factorial * (m + a).factorial : ℕ) : ℝ)) := by
      ext m
      rw [mul_div_cancel_left₀ _ two_ne_zero, pow_add, pow_mul, hsq]
      push_cast
      calc
        x ^ ((a : ℝ) / 2) *
              (x ^ m * Real.sqrt x ^ a / ((m.factorial : ℝ) * ((m + a).factorial : ℝ)))
            = (x ^ ((a : ℝ) / 2) * Real.sqrt x ^ a) *
                (x ^ m / ((m.factorial : ℝ) * ((m + a).factorial : ℝ))) := by ring
        _ = x ^ a * (x ^ m / ((m.factorial : ℝ) * ((m + a).factorial : ℝ))) := by rw [hpow]
    simp_rw [hterm] at hsum
    rw [← hsum.tsum_eq, tsum_mul_left]

/-- For `s ≥ 0` and `x ≥ 0`, `(besselEntryReal s).evalAt x = x ^ (s / 2) * I_s(2 √x)`. -/
theorem besselEntryReal_evalAt_of_nonneg {s : ℤ} (hs : 0 ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    (besselEntryReal s).evalAt x =
      x ^ ((s : ℝ) / 2) * Real.besselI s (2 * Real.sqrt x) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hs
  simpa using besselEntryReal_evalAt_natCast a hx

/-- For every `s : ℤ` and `0 < x`, `(besselEntryReal s).evalAt x = x ^ (s / 2) * I_s(2 √x)`. -/
theorem besselEntryReal_evalAt_of_pos (s : ℤ) {x : ℝ} (hx : 0 < x) :
    (besselEntryReal s).evalAt x =
      x ^ ((s : ℝ) / 2) * Real.besselI s (2 * Real.sqrt x) := by
  rcases le_or_gt 0 s with hs | hs
  · exact besselEntryReal_evalAt_of_nonneg hs hx.le
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -s)
    have hs_eq : s = -(a : ℤ) := by omega
    rw [besselEntryReal_evalAt_eq_tsum, ite_eq_right (not_le.mpr hs)]
    have hbessel :
        Real.besselI (s : ℝ) (2 * Real.sqrt x) = Real.besselI (a : ℤ) (2 * Real.sqrt x) := by
      rw [hs_eq, Int.cast_neg, Real.besselI_neg_int]
    have hxpow : x ^ ((s : ℝ) / 2) = (x ^ ((a : ℝ) / 2))⁻¹ := by
      rw [hs_eq, Int.cast_neg, Int.cast_natCast, neg_div, Real.rpow_neg hx.le]
    have ha_ne : (x ^ ((a : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hmul := besselEntryReal_evalAt_natCast a hx.le
    rw [besselEntryReal_evalAt_eq_tsum, ite_eq_left (Int.natCast_nonneg a), Int.toNat_natCast]
      at hmul
    have hsq : x ^ ((a : ℝ) / 2) * x ^ ((a : ℝ) / 2) = x ^ a := by
      rw [← Real.rpow_add hx, show (a : ℝ) / 2 + (a : ℝ) / 2 = a by ring, Real.rpow_natCast]
    have hxa_ne : (x ^ a : ℝ) ≠ 0 := pow_ne_zero a hx.ne'
    rw [hbessel, hxpow, show ((-s).toNat : ℕ) = a by omega]
    calc
      ∑' m : ℕ, x ^ m / ((m.factorial * (m + a).factorial : ℕ) : ℝ)
          = (x ^ a)⁻¹ *
              (x ^ a * ∑' m : ℕ, x ^ m / ((m.factorial * (m + a).factorial : ℕ) : ℝ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hxa_ne, one_mul]
      _ = (x ^ a)⁻¹ * (x ^ ((a : ℝ) / 2) * Real.besselI a (2 * Real.sqrt x)) := by
            simpa using congrArg ((x ^ a)⁻¹ * ·) hmul
      _ = (x ^ ((a : ℝ) / 2))⁻¹ * Real.besselI (a : ℤ) (2 * Real.sqrt x) := by
            rw [← hsq, mul_inv, Int.cast_natCast]
            field_simp [ha_ne]

/-- **Analytic Gessel determinant identity (for all `x : ℝ`)**:
the series $\sum_{n \ge 0} \mathrm{lisLeCount}(n, k) \frac{x^n}{(n!)^2}$ converges to
`det (gesselRealMatrix k x)`. -/
theorem hasSum_det_gesselRealMatrix (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (lisLeCount n k : ℝ) * x ^ n / ((n.factorial : ℝ) ^ 2))
      (gesselRealMatrix k x).det := by
  let M : Matrix (Fin k) (Fin k) (PowerSeries.IsEntire.subring ℝ) :=
    Matrix.of fun i j : Fin k ↦
      ⟨besselEntryReal ((i : ℤ) - (j : ℤ)),
        PowerSeries.IsEntire.mem_subring.mpr (isEntire_besselEntryReal _)⟩
  have hsub :
      (PowerSeries.IsEntire.subring ℝ).subtype.mapMatrix M =
        (PowerSeries.map (Rat.castHom ℝ)).mapMatrix (gesselMatrix k) := by
    ext i j
    simp [M, gesselMatrix_def, besselEntryReal_def]
  have hdet_coe :
      ((M.det : PowerSeries.IsEntire.subring ℝ) : PowerSeries ℝ) =
        PowerSeries.map (Rat.castHom ℝ) (gesselMatrix k).det := by
    have h1 := ((PowerSeries.IsEntire.subring ℝ).subtype).map_det M
    have h2 := (PowerSeries.map (Rat.castHom ℝ)).map_det (gesselMatrix k)
    rw [hsub] at h1
    exact h1.trans h2.symm
  have hentire : (PowerSeries.map (Rat.castHom ℝ) (gesselMatrix k).det).IsEntire := by
    rw [← hdet_coe]
    exact PowerSeries.IsEntire.mem_subring.mp M.det.2
  have heval :
      (PowerSeries.map (Rat.castHom ℝ) (gesselMatrix k).det).evalAt x =
        (gesselRealMatrix k x).det := by
    have heval_M : (PowerSeries.IsEntire.evalAtHom ℝ x).mapMatrix M = gesselRealMatrix k x := by
      ext i j
      simp [M, gesselRealMatrix_def]
    have hdet_eval := (PowerSeries.IsEntire.evalAtHom ℝ x).map_det M
    rw [heval_M, PowerSeries.IsEntire.evalAtHom_apply, hdet_coe] at hdet_eval
    exact hdet_eval
  have hsum := hentire.hasSum_evalAt x
  rw [heval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_map, eq_ratCast, coeff_det_gesselMatrix, smul_eq_mul]
  push_cast
  ring

/-- **Analytic Gessel determinant identity for $u_k(n)$ (for all `x : ℝ`)**:
$\det(\mathrm{gesselRealMatrix}(k, x)) = 1 + \sum_{n \ge 0} u_k(n) \frac{x^n}{(n!)^2}$. -/
theorem det_gesselRealMatrix_eq_one_add_tsum_uCount (k : ℕ) (x : ℝ) :
    (gesselRealMatrix k x).det =
      1 + ∑' n : ℕ, (uCount k n : ℝ) * x ^ n / ((n.factorial : ℝ) ^ 2) := by
  have hs := hasSum_det_gesselRealMatrix k x
  have h0 : (lisLeCount 0 k : ℝ) * x ^ 0 / ((Nat.factorial 0 : ℝ) ^ 2) = 1 := by
    rw [lisLeCount_zero]
    norm_num
  have hu0 : (uCount k 0 : ℝ) * x ^ 0 / ((Nat.factorial 0 : ℝ) ^ 2) = 0 := by
    have hu : uCount k 0 = 0 := by
      rw [uCount_def]
      exact Finset.sum_eq_zero fun i hi ↦
        lisCount_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hi).1; omega)
    rw [hu]
    norm_num
  have hsucc (n : ℕ) :
      (lisLeCount (n + 1) k : ℝ) * x ^ (n + 1) / (((n + 1).factorial : ℝ) ^ 2) =
        (uCount k (n + 1) : ℝ) * x ^ (n + 1) / (((n + 1).factorial : ℝ) ^ 2) := by
    rw [uCount_eq_lisLeCount (by omega)]
  have hsum_u :
      Summable fun n : ℕ ↦ (uCount k n : ℝ) * x ^ n / ((n.factorial : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [← hsucc]
    exact (summable_nat_add_iff 1).mpr hs.summable
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, h0]
  congr 1
  rw [hsum_u.tsum_eq_zero_add, hu0, zero_add]
  exact tsum_congr hsucc

/-- **Gessel's determinantal identity (modified-Bessel form for $x > 0$)**:
for every `k : ℕ` and every `x > 0`,
$\sum_{n \ge 0} \mathrm{lisLeCount}(n, k) \frac{x^n}{(n!)^2} =
\det\bigl(x^{(i-j)/2} I_{i-j}(2\sqrt{x})\bigr)_{0 \le i, j < k}$. -/
theorem hasSum_det_besselI_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (lisLeCount n k : ℝ) * x ^ n / ((n.factorial : ℝ) ^ 2))
      (Matrix.of fun i j : Fin k ↦
        x ^ (((i : ℤ) - (j : ℤ) : ℝ) / 2) *
          Real.besselI (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) (2 * Real.sqrt x)).det := by
  have hmat :
      gesselRealMatrix k x =
        Matrix.of fun i j : Fin k ↦
          x ^ (((i : ℤ) - (j : ℤ) : ℝ) / 2) *
            Real.besselI (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) (2 * Real.sqrt x) := by
    ext i j
    rw [gesselRealMatrix_def, Matrix.of_apply, Matrix.of_apply]
    simpa only [Int.cast_sub] using besselEntryReal_evalAt_of_pos ((i : ℤ) - (j : ℤ)) hx
  rw [← hmat]
  exact hasSum_det_gesselRealMatrix k x

/-- **Gessel's determinantal identity ($u_k$ modified-Bessel form for $x > 0$)**:
for every `k : ℕ` and every `x > 0`,
$\det\bigl(x^{(i-j)/2} I_{i-j}(2\sqrt{x})\bigr)_{0 \le i, j < k} =
1 + \sum_{n \ge 0} u_k(n) \frac{x^n}{(n!)^2}$. -/
theorem det_besselI_eq_one_add_tsum_uCount_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (Matrix.of fun i j : Fin k ↦
        x ^ (((i : ℤ) - (j : ℤ) : ℝ) / 2) *
          Real.besselI (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) (2 * Real.sqrt x)).det =
      1 + ∑' n : ℕ, (uCount k n : ℝ) * x ^ n / ((n.factorial : ℝ) ^ 2) := by
  rw [← (hasSum_det_besselI_of_pos k hx).tsum_eq, (hasSum_det_gesselRealMatrix k x).tsum_eq]
  exact det_gesselRealMatrix_eq_one_add_tsum_uCount k x

end Papers.arxiv_2609_02220.PermLIS
