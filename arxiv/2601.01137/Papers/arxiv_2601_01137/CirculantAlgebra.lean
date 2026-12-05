module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2601_01137.Defs

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Bivariate Group Algebra CRT Isomorphism and Circulant Polynomial Algebra

Section III algebraic machinery for coprime bivariate bicycle (BB) codes (`arXiv:2601.01137v1`):
1. `bivariateGroupAlgEquiv`, `cyclicGroupAlgEquivPolyQuot`, `bivariateGroupAlgEquivPolyQuot`, and
   `bivariateGroupAlgEquivPolyQuot_sum_polyCirculantVec` establishing
   `𝔽₂[ℤ_ℓ × ℤ_m] ≃ₐ[𝔽₂] 𝔽₂[ℤ_N] ≃ₐ[𝔽₂] 𝔽₂[X] ⧸ Ideal.span {X ^ N - 1}`.
2. `polyCirculantMatrix_eq_groupCirculant`, `CoprimeBBCode.toCSSCode_hX_eq_bivariateBicycleCode`,
   and `CoprimeBBCode.toCSSCode_hZ_eq_bivariateBicycleCode` linking `C.toCSSCode` to
   `QuantumCoding.CSSCode.bivariateBicycleCode`.
3. Circulant matrix polynomial algebra modulo `X ^ N - 1`:
   `codewordToPoly_polyCirculantMatrix_mulVec`, `polyCirculantMatrix_mul`,
   `polyCirculantMatrix_comm`, `range_polyCirculantMatrix_eq_cyclicCode`,
   `polyCirculantMatrix_transpose_mulVec`, and `dvd_codewordToPoly_coordRev_iff`.
-/

public section

namespace Papers.arxiv_2601_01137

open Polynomial QuantumCoding TauCeti
open scoped Matrix

/-! ### Bivariate Group Algebra and Quotient Ring Isomorphisms (Section III) -/

/-- When `ℓ` and `m` are coprime, the Chinese Remainder Theorem equivalence
`(ZMod ℓ × ZMod m) ≃+ ZMod (ℓ * m)` induces a `ZMod 2`-algebra isomorphism
`AddMonoidAlgebra (ZMod 2) (ZMod ℓ × ZMod m) ≃ₐ[ZMod 2] AddMonoidAlgebra (ZMod 2)
  (ZMod (ℓ * m))`. -/
noncomputable def bivariateGroupAlgEquiv {ℓ m : ℕ} (hcop : Nat.Coprime ℓ m) :
    AddMonoidAlgebra (ZMod 2) (ZMod ℓ × ZMod m) ≃ₐ[ZMod 2]
      AddMonoidAlgebra (ZMod 2) (ZMod (ℓ * m)) :=
  AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (ZMod.chineseRemainder hcop).toAddEquiv.symm

/-- Defining equation for `bivariateGroupAlgEquiv`. -/
theorem bivariateGroupAlgEquiv_def {ℓ m : ℕ} (hcop : Nat.Coprime ℓ m) :
    bivariateGroupAlgEquiv hcop =
      AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (ZMod.chineseRemainder hcop).toAddEquiv.symm :=
  (rfl)

/-- Evaluation of `bivariateGroupAlgEquiv` on basis elements. -/
@[simp]
theorem bivariateGroupAlgEquiv_single {ℓ m : ℕ} (hcop : Nat.Coprime ℓ m)
    (p : ZMod ℓ × ZMod m) (c : ZMod 2) :
    bivariateGroupAlgEquiv hcop (AddMonoidAlgebra.single p c) =
      AddMonoidAlgebra.single ((ZMod.chineseRemainder hcop).symm p) c :=
  AddMonoidAlgebra.domCongr_single _ _ _

/-- Evaluation of `(bivariateGroupAlgEquiv hcop).symm` on basis elements. -/
@[simp]
theorem bivariateGroupAlgEquiv_symm_single {ℓ m : ℕ} (hcop : Nat.Coprime ℓ m)
    (k : ZMod (ℓ * m)) (c : ZMod 2) :
    (bivariateGroupAlgEquiv hcop).symm (AddMonoidAlgebra.single k c) =
      AddMonoidAlgebra.single (ZMod.chineseRemainder hcop k) c := by
  rw [(bivariateGroupAlgEquiv hcop).symm_apply_eq, bivariateGroupAlgEquiv_single,
    RingEquiv.symm_apply_apply]

private lemma mk_X_pow_mod_eq (N m : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1}) X) ^ (m % N) =
      (Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1}) X) ^ m := by
  have hpow : (Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1}) X) ^ N = 1 := by
    have h0 : Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1})
        ((X : (ZMod 2)[X]) ^ N - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at h0
  conv_rhs => rw [← Nat.mod_add_div m N]
  rw [pow_add, pow_mul, hpow, one_pow, mul_one]

private noncomputable def cyclicGroupToPolyQuotMonoidHom (N : ℕ) [NeZero N] :
    Multiplicative (ZMod N) →* ((ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ N - 1}) where
  toFun x := (Ideal.Quotient.mk _ X) ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change (Ideal.Quotient.mk _ X) ^ (x.toAdd + y.toAdd).val =
      (Ideal.Quotient.mk _ X) ^ x.toAdd.val * (Ideal.Quotient.mk _ X) ^ y.toAdd.val
    rw [ZMod.val_add, mk_X_pow_mod_eq, pow_add]

private lemma single_one_pow (N k : ℕ) :
    (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod 2)) ^ k =
      AddMonoidAlgebra.single (k : ZMod N) (1 : ZMod 2) := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_add, Nat.cast_one]

/-- Canonical `ZMod 2`-algebra isomorphism between the cyclic group algebra
`AddMonoidAlgebra (ZMod 2) (ZMod N)` and `(ZMod 2)[X] ⧸ Ideal.span {X ^ N - 1}`. -/
noncomputable def cyclicGroupAlgEquivPolyQuot (N : ℕ) [NeZero N] :
    AddMonoidAlgebra (ZMod 2) (ZMod N) ≃ₐ[ZMod 2]
      (ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ N - 1} :=
  let fwd := AddMonoidAlgebra.lift (ZMod 2)
    ((ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ N - 1})
    (ZMod N) (cyclicGroupToPolyQuotMonoidHom N)
  let bwd := Ideal.Quotient.liftₐ (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1})
    (Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod 2)))
    fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      have haeval : Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod 2))
          ((X : (ZMod 2)[X]) ^ N - 1) = 0 := by
        rw [map_sub, map_pow, Polynomial.aeval_X, map_one, single_one_pow, ZMod.natCast_self,
          ← AddMonoidAlgebra.one_def, sub_self]
      rw [map_mul, haeval, zero_mul]
  have hbwd_mk : ∀ p : (ZMod 2)[X], bwd (Ideal.Quotient.mk _ p) =
      Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod 2)) p := fun _ ↦ rfl
  AlgEquiv.ofAlgHom fwd bwd
    (by
      ext q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      suffices h : fwd.comp (bwd.comp (Ideal.Quotient.mkₐ (ZMod 2) _)) =
          Ideal.Quotient.mkₐ (ZMod 2) _ from AlgHom.congr_fun h p
      refine Polynomial.algHom_ext ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hbwd_mk, Polynomial.aeval_X]
      dsimp only [fwd]; rw [AddMonoidAlgebra.lift_single]
      have h1 : (1 : ZMod N).val = 1 % N := by simpa using ZMod.val_natCast N 1
      simp [cyclicGroupToPolyQuotMonoidHom, h1, mk_X_pow_mod_eq])
    (by
      refine AddMonoidAlgebra.algHom_ext'
        (MonoidHom.ext fun x ↦ by
          change bwd (fwd (AddMonoidAlgebra.single x.toAdd 1)) = AddMonoidAlgebra.single x.toAdd 1
          dsimp only [fwd]; rw [AddMonoidAlgebra.lift_single]
          change bwd ((1 : ZMod 2) • (Ideal.Quotient.mk _ X) ^ x.toAdd.val) = _
          rw [one_smul, map_pow, hbwd_mk, Polynomial.aeval_X, single_one_pow,
            ZMod.natCast_zmod_val])
        (AlgHom.ext fun c ↦ by
          change bwd (fwd (AddMonoidAlgebra.single 0 c)) = AddMonoidAlgebra.single 0 c
          dsimp only [fwd]
          rw [AddMonoidAlgebra.lift_single, ofAdd_zero, map_one,
            ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
            AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]))

/-- Evaluation of `cyclicGroupAlgEquivPolyQuot` on basis elements. -/
@[simp]
theorem cyclicGroupAlgEquivPolyQuot_single (N : ℕ) [NeZero N] (k : ZMod N) (c : ZMod 2) :
    cyclicGroupAlgEquivPolyQuot N (AddMonoidAlgebra.single k c) =
      c • (Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1}) X) ^ k.val := by
  simp [cyclicGroupAlgEquivPolyQuot, cyclicGroupToPolyQuotMonoidHom]

/-- Evaluation of `(cyclicGroupAlgEquivPolyQuot N).symm` on quotient classes. -/
@[simp]
theorem cyclicGroupAlgEquivPolyQuot_symm_mk (N : ℕ) [NeZero N] (p : (ZMod 2)[X]) :
    (cyclicGroupAlgEquivPolyQuot N).symm
        (Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ N - 1}) p) =
      Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod 2)) p :=
  (rfl)

/-- Composite `ZMod 2`-algebra isomorphism between the bivariate group algebra
`AddMonoidAlgebra (ZMod 2) (ZMod ℓ × ZMod m)` and the univariate quotient polynomial algebra
`(ZMod 2)[X] ⧸ Ideal.span {X ^ (ℓ * m) - 1}` for coprime `ℓ, m`. -/
noncomputable def bivariateGroupAlgEquivPolyQuot {ℓ m : ℕ} [NeZero (ℓ * m)]
    (hcop : Nat.Coprime ℓ m) :
    AddMonoidAlgebra (ZMod 2) (ZMod ℓ × ZMod m) ≃ₐ[ZMod 2]
      (ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ (ℓ * m) - 1} :=
  (bivariateGroupAlgEquiv hcop).trans (cyclicGroupAlgEquivPolyQuot (ℓ * m))

/-- Defining equation for `bivariateGroupAlgEquivPolyQuot`. -/
theorem bivariateGroupAlgEquivPolyQuot_def {ℓ m : ℕ} [NeZero (ℓ * m)]
    (hcop : Nat.Coprime ℓ m) :
    bivariateGroupAlgEquivPolyQuot hcop =
      (bivariateGroupAlgEquiv hcop).trans (cyclicGroupAlgEquivPolyQuot (ℓ * m)) :=
  (rfl)

/-- Under `bivariateGroupAlgEquivPolyQuot hcop`, the bivariate group-algebra element
representing `polyCirculantVec (ℓ * m) f` maps to `Ideal.Quotient.mk _ f`. -/
theorem bivariateGroupAlgEquivPolyQuot_sum_polyCirculantVec {ℓ m : ℕ} [NeZero ℓ] [NeZero m]
    (hcop : Nat.Coprime ℓ m) (f : (ZMod 2)[X]) :
    bivariateGroupAlgEquivPolyQuot hcop
        (∑ p : ZMod ℓ × ZMod m,
          AddMonoidAlgebra.single p
            ((polyCirculantVec (ℓ * m) f ∘ (ZMod.chineseRemainder hcop).symm) p)) =
      Ideal.Quotient.mk (Ideal.span {(X : (ZMod 2)[X]) ^ (ℓ * m) - 1}) f := by
  let I : Ideal (ZMod 2)[X] := Ideal.span {(X : (ZMod 2)[X]) ^ (ℓ * m) - 1}
  let r : (ZMod 2)[X] := f % (X ^ (ℓ * m) - 1)
  have hm_monic : (X ^ (ℓ * m) - 1 : (ZMod 2)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne (ℓ * m))
  have hm_deg : (X ^ (ℓ * m) - 1 : (ZMod 2)[X]).natDegree = ℓ * m := by
    simpa only [C_1] using natDegree_X_pow_sub_C (R := ZMod 2) (n := ℓ * m) (a := 1)
  have hr_deg : r.natDegree < ℓ * m := by
    have hlt := Polynomial.degree_mod_lt f hm_monic.ne_zero
    by_cases hr0 : r = 0
    · simp [r, hr0, NeZero.pos (ℓ * m)]
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hm_monic.ne_zero,
        hm_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hval : ∀ {N : ℕ} [NeZero N] (i : Fin N),
      ((ZMod.finEquiv N).toEquiv i : ZMod N).val = (i : ℕ) := fun {N} _ i ↦ by
    rcases N with _ | n <;> [exact absurd rfl (NeZero.ne 0); rfl]
  rw [bivariateGroupAlgEquivPolyQuot_def, AlgEquiv.trans_apply, map_sum]
  simp only [bivariateGroupAlgEquiv_single, Function.comp_apply]
  rw [map_sum]
  simp only [cyclicGroupAlgEquivPolyQuot_single]
  change (∑ p : ZMod ℓ × ZMod m,
      polyCirculantVec (ℓ * m) f ((ZMod.chineseRemainder hcop).toEquiv.symm p) •
        (Ideal.Quotient.mk I X) ^ ((ZMod.chineseRemainder hcop).toEquiv.symm p).val) =
      Ideal.Quotient.mk I f
  rw [Equiv.sum_comp (ZMod.chineseRemainder hcop).toEquiv.symm
    (fun k : ZMod (ℓ * m) ↦ polyCirculantVec (ℓ * m) f k • (Ideal.Quotient.mk I X) ^ k.val)]
  rw [← Equiv.sum_comp (ZMod.finEquiv (ℓ * m)).toEquiv
    (fun k : ZMod (ℓ * m) ↦ polyCirculantVec (ℓ * m) f k • (Ideal.Quotient.mk I X) ^ k.val)]
  have hsum : (∑ i : Fin (ℓ * m),
      polyCirculantVec (ℓ * m) f ((ZMod.finEquiv (ℓ * m)).toEquiv i) •
        (Ideal.Quotient.mk I X) ^ ((ZMod.finEquiv (ℓ * m)).toEquiv i).val) =
      Ideal.Quotient.mk I r := by
    have hterm : ∀ i : Fin (ℓ * m),
        polyCirculantVec (ℓ * m) f ((ZMod.finEquiv (ℓ * m)).toEquiv i) •
          (Ideal.Quotient.mk I X) ^ ((ZMod.finEquiv (ℓ * m)).toEquiv i).val =
          Ideal.Quotient.mkₐ (ZMod 2) I (C (r.coeff (i : ℕ)) * X ^ (i : ℕ)) := by
      intro i
      rw [← Polynomial.smul_eq_C_mul, map_smul, map_pow, Ideal.Quotient.mkₐ_eq_mk,
        polyCirculantVec_def, hval i]
    simp_rw [hterm, ← map_sum, Ideal.Quotient.mkₐ_eq_mk]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (r.coeff j) * X ^ j)]
    have hr_sum : ∑ j ∈ Finset.range (ℓ * m), C (r.coeff j) * X ^ j =
        ∑ j ∈ Finset.range (r.natDegree + 1), C (r.coeff j) * X ^ j := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hr_deg)) ?_).symm
      intro j hj hnot
      rw [Finset.mem_range] at hj hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hnot), map_zero, zero_mul]
    rw [hr_sum, ← Polynomial.as_sum_range_C_mul_X_pow r]
  rw [hsum]
  have h0 : Ideal.Quotient.mk I ((X : (ZMod 2)[X]) ^ (ℓ * m) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  calc Ideal.Quotient.mk I r
      = 0 * Ideal.Quotient.mk I (f / (X ^ (ℓ * m) - 1)) + Ideal.Quotient.mk I r := by
          rw [zero_mul, zero_add]
    _ = Ideal.Quotient.mk I ((X ^ (ℓ * m) - 1) * (f / (X ^ (ℓ * m) - 1)) + r) := by
          rw [← h0, map_add, map_mul]
    _ = Ideal.Quotient.mk I f := by
          rw [EuclideanDomain.div_add_mod]

/-! ### Connection to Canonical `QuantumCoding.CSSCode` Carriers -/

private lemma polyCirculantMatrix_apply (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) (i j : Fin N) :
    polyCirculantMatrix N f i j =
      polyCirculantVec N f ((ZMod.finEquiv N).toEquiv i - (ZMod.finEquiv N).toEquiv j) := by
  rw [polyCirculantMatrix_def]
  simp

/-- `polyCirculantMatrix N f` is the reindexing of `QuantumCoding.CSSCode.groupCirculant` along
`(ZMod.finEquiv N).toEquiv.symm`. -/
theorem polyCirculantMatrix_eq_groupCirculant (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) :
    polyCirculantMatrix N f =
      (CSSCode.groupCirculant (polyCirculantVec N f)).reindex
        (ZMod.finEquiv N).toEquiv.symm (ZMod.finEquiv N).toEquiv.symm := by
  ext i j; simp [polyCirculantMatrix_apply]

/-- Equivalence between bivariate group indices `ZMod ℓ × ZMod m` and cyclic indices `Fin C.N`
induced by `ZMod.chineseRemainder C.hcop` and `ZMod.finEquiv C.N`. -/
def CoprimeBBCode.indexEquiv {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) : (ZMod ℓ × ZMod m) ≃ Fin C.N :=
  (ZMod.chineseRemainder C.hcop).toEquiv.symm.trans (ZMod.finEquiv C.N).toEquiv.symm

/-- Defining equation for `CoprimeBBCode.indexEquiv`. -/
theorem CoprimeBBCode.indexEquiv_def {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) :
    C.indexEquiv =
      (ZMod.chineseRemainder C.hcop).toEquiv.symm.trans (ZMod.finEquiv C.N).toEquiv.symm :=
  (rfl)

/-- Evaluation of `CoprimeBBCode.indexEquiv.symm`. -/
@[simp]
theorem CoprimeBBCode.indexEquiv_symm_apply {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) (i : Fin C.N) :
    C.indexEquiv.symm i = ZMod.chineseRemainder C.hcop ((ZMod.finEquiv C.N).toEquiv i) :=
  (rfl)

/-- Equivalence between two-block bivariate group indices
`(ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)` and physical qubit indices `Fin (C.N + C.N)`. -/
def CoprimeBBCode.qubitEquiv {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) :
    ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) ≃ Fin (C.N + C.N) :=
  (Equiv.sumCongr C.indexEquiv C.indexEquiv).trans finSumFinEquiv

/-- Defining equation for `CoprimeBBCode.qubitEquiv`. -/
theorem CoprimeBBCode.qubitEquiv_def {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) :
    C.qubitEquiv = (Equiv.sumCongr C.indexEquiv C.indexEquiv).trans finSumFinEquiv :=
  (rfl)

/-- Evaluation of `CoprimeBBCode.qubitEquiv.symm`. -/
@[simp]
theorem CoprimeBBCode.qubitEquiv_symm_apply {ℓ m : ℕ} (C : CoprimeBBCode ℓ m)
    (j : Fin (C.N + C.N)) :
    C.qubitEquiv.symm j =
      Equiv.sumCongr C.indexEquiv.symm C.indexEquiv.symm (finSumFinEquiv.symm j) :=
  (rfl)

private lemma sub_eq_crt_symm_sub {ℓ m : ℕ} (hcop : Nat.Coprime ℓ m) (x y : ZMod (ℓ * m)) :
    x - y = (ZMod.chineseRemainder hcop).symm
      (ZMod.chineseRemainder hcop x - ZMod.chineseRemainder hcop y) := by
  rw [← map_sub, RingEquiv.symm_apply_apply]

/-- `C.toCSSCode.hX` is the reindexing of `(CSSCode.bivariateBicycleCode ℓ m hA hB).hX` along
`C.indexEquiv` and `C.qubitEquiv`. -/
theorem CoprimeBBCode.toCSSCode_hX_eq_bivariateBicycleCode {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) :
    C.toCSSCode.hX =
      (CSSCode.bivariateBicycleCode ℓ m
        (polyCirculantVec C.N C.a ∘ (ZMod.chineseRemainder C.hcop).symm)
        (polyCirculantVec C.N C.b ∘ (ZMod.chineseRemainder C.hcop).symm)).hX.reindex
        C.indexEquiv C.qubitEquiv := by
  let hA := polyCirculantVec C.N C.a ∘ (ZMod.chineseRemainder C.hcop).symm
  let hB := polyCirculantVec C.N C.b ∘ (ZMod.chineseRemainder C.hcop).symm
  ext i j
  change C.toCSSCode.hX i j =
    (Matrix.fromCols (CSSCode.groupCirculant hA) (CSSCode.groupCirculant hB))
      (C.indexEquiv.symm i) (C.qubitEquiv.symm j)
  rw [toCSSCode_def, HX_def, matrixA_def, matrixB_def]
  simp only [Matrix.submatrix_apply, id_eq, qubitEquiv_symm_apply]
  rcases hj : finSumFinEquiv.symm j with s | s <;>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, polyCirculantMatrix_apply, CSSCode.groupCirculant_apply,
      indexEquiv_symm_apply, hA, hB] <;>
    exact congrArg (polyCirculantVec C.N _) (sub_eq_crt_symm_sub C.hcop _ _)

/-- `C.toCSSCode.hZ` is the reindexing of `(CSSCode.bivariateBicycleCode ℓ m hA hB).hZ` along
`C.indexEquiv` and `C.qubitEquiv`. -/
theorem CoprimeBBCode.toCSSCode_hZ_eq_bivariateBicycleCode {ℓ m : ℕ} (C : CoprimeBBCode ℓ m) :
    C.toCSSCode.hZ =
      (CSSCode.bivariateBicycleCode ℓ m
        (polyCirculantVec C.N C.a ∘ (ZMod.chineseRemainder C.hcop).symm)
        (polyCirculantVec C.N C.b ∘ (ZMod.chineseRemainder C.hcop).symm)).hZ.reindex
        C.indexEquiv C.qubitEquiv := by
  let hA := polyCirculantVec C.N C.a ∘ (ZMod.chineseRemainder C.hcop).symm
  let hB := polyCirculantVec C.N C.b ∘ (ZMod.chineseRemainder C.hcop).symm
  ext i j
  change C.toCSSCode.hZ i j =
    (Matrix.fromCols (CSSCode.groupCirculant hB)ᵀ (CSSCode.groupCirculant hA)ᵀ)
      (C.indexEquiv.symm i) (C.qubitEquiv.symm j)
  rw [toCSSCode_def, HZ_def, matrixA_def, matrixB_def]
  simp only [Matrix.submatrix_apply, id_eq, qubitEquiv_symm_apply]
  rcases hj : finSumFinEquiv.symm j with s | s <;>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.transpose_apply, polyCirculantMatrix_apply,
      CSSCode.groupCirculant_apply, indexEquiv_symm_apply, hA, hB] <;>
    exact congrArg (polyCirculantVec C.N _) (sub_eq_crt_symm_sub C.hcop _ _)

/-! ### Circulant Matrix Polynomial Algebra -/

private lemma X_pow_sub_one_monic (N : ℕ) [NeZero N] : (X ^ N - 1 : (ZMod 2)[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne N)

private lemma natDegree_X_pow_sub_one (N : ℕ) : (X ^ N - 1 : (ZMod 2)[X]).natDegree = N := by
  simpa only [C_1] using natDegree_X_pow_sub_C (R := ZMod 2) (n := N) (a := 1)

/-- Reduction modulo `X ^ N - 1` leaves polynomials of degree `< N` unchanged. -/
theorem mod_X_pow_sub_one_eq_of_natDegree_lt {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : p.natDegree < N) : p % (X ^ N - 1) = p := by
  refine (Polynomial.mod_eq_self_iff (X_pow_sub_one_monic N).ne_zero).mpr ?_
  rw [Polynomial.degree_eq_natDegree (X_pow_sub_one_monic N).ne_zero, natDegree_X_pow_sub_one]
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [Polynomial.degree_eq_natDegree hp0]; exact WithBot.coe_lt_coe.mpr hp

/-- The remainder `p % (X ^ N - 1)` has `natDegree < N` when `N ≠ 0`. -/
theorem mod_X_pow_sub_one_natDegree_lt {N : ℕ} [NeZero N] (p : (ZMod 2)[X]) :
    (p % (X ^ N - 1)).natDegree < N := by
  have hlt := Polynomial.degree_mod_lt p (X_pow_sub_one_monic N).ne_zero
  by_cases h0 : p % (X ^ N - 1) = 0
  · simp [h0, NeZero.pos N]
  · rw [Polynomial.degree_eq_natDegree h0,
      Polynomial.degree_eq_natDegree (X_pow_sub_one_monic N).ne_zero,
      natDegree_X_pow_sub_one] at hlt
    exact WithBot.coe_lt_coe.mp hlt

/-- Two polynomials have the same remainder modulo `X ^ N - 1` iff `X ^ N - 1` divides their
difference. -/
theorem mod_X_pow_sub_one_eq_iff {N : ℕ} [NeZero N] (p q : (ZMod 2)[X]) :
    p % (X ^ N - 1) = q % (X ^ N - 1) ↔ (X ^ N - 1 : (ZMod 2)[X]) ∣ p - q := by
  set m : (ZMod 2)[X] := X ^ N - 1
  have hm0 : m ≠ 0 := (X_pow_sub_one_monic N).ne_zero
  have hp : m * (p / m) + p % m = p := EuclideanDomain.div_add_mod p m
  have hq : m * (q / m) + q % m = q := EuclideanDomain.div_add_mod q m
  refine ⟨fun h ↦ ⟨p / m - q / m, by (conv_lhs => rw [← hp, ← hq, h]); ring⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  by_contra hne
  have hsub0 : q % m - p % m ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [← hp, ← hq] at hd
  have hdiff : m * (p / m - q / m - d) = q % m - p % m := by rw [mul_sub, ← hd]; ring
  have hfac0 : p / m - q / m - d ≠ 0 := fun h0 ↦ hsub0 (by simp [← hdiff, h0])
  have hdeg_lhs : m.degree ≤ (m * (p / m - q / m - d)).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hfac0]
    exact le_add_of_nonneg_right (WithBot.coe_le_coe.mpr (Nat.zero_le _))
  exact not_lt_of_ge (hdiff ▸ hdeg_lhs) (lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    (max_lt (Polynomial.degree_mod_lt q hm0) (Polynomial.degree_mod_lt p hm0)))

private lemma X_pow_sub_one_dvd_self_sub_mod {N : ℕ} [NeZero N] (p : (ZMod 2)[X]) :
    (X ^ N - 1 : (ZMod 2)[X]) ∣ p - p % (X ^ N - 1) :=
  (mod_X_pow_sub_one_eq_iff p (p % (X ^ N - 1))).mp
    (mod_X_pow_sub_one_eq_of_natDegree_lt (mod_X_pow_sub_one_natDegree_lt p)).symm

/-- For `g ∣ X ^ N - 1`, divisibility by `g` is invariant under reduction modulo `X ^ N - 1`. -/
theorem dvd_mod_X_pow_sub_one_iff {N : ℕ} [NeZero N] {g : (ZMod 2)[X]}
    (hg : g ∣ X ^ N - 1) (p : (ZMod 2)[X]) : g ∣ p % (X ^ N - 1) ↔ g ∣ p := by
  have hd := dvd_trans hg (X_pow_sub_one_dvd_self_sub_mod p)
  exact ⟨fun h ↦ by simpa using dvd_add hd h, fun h ↦ by simpa using dvd_sub h hd⟩

/-- Addition of remainders modulo `X ^ N - 1` equals the remainder of the sum. -/
theorem mod_add_mod_X_pow_sub_one {N : ℕ} [NeZero N] (p q : (ZMod 2)[X]) :
    p % (X ^ N - 1) + q % (X ^ N - 1) = (p + q) % (X ^ N - 1) := by
  rw [← mod_X_pow_sub_one_eq_of_natDegree_lt
    (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (mod_X_pow_sub_one_natDegree_lt p) (mod_X_pow_sub_one_natDegree_lt q))),
    mod_X_pow_sub_one_eq_iff,
    show (p % (X ^ N - 1) + q % (X ^ N - 1)) - (p + q) =
      -((p - p % (X ^ N - 1)) + (q - q % (X ^ N - 1))) by ring, dvd_neg]
  exact dvd_add (X_pow_sub_one_dvd_self_sub_mod p) (X_pow_sub_one_dvd_self_sub_mod q)

/-- Multiplication absorbs inner reduction modulo `X ^ N - 1`. -/
theorem mul_mod_X_pow_sub_one {N : ℕ} [NeZero N] (p q : (ZMod 2)[X]) :
    (p * (q % (X ^ N - 1))) % (X ^ N - 1) = (p * q) % (X ^ N - 1) := by
  rw [mod_X_pow_sub_one_eq_iff,
    show p * (q % (X ^ N - 1)) - p * q = -(p * (q - q % (X ^ N - 1))) by ring, dvd_neg]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_self_sub_mod q) p

private lemma X_pow_mod_X_pow_sub_one (N : ℕ) [NeZero N] (m : ℕ) :
    ((X : (ZMod 2)[X]) ^ m) % (X ^ N - 1) = X ^ (m % N) := by
  have hlt : (X ^ (m % N) : (ZMod 2)[X]).natDegree < N := by
    simpa using Nat.mod_lt m (NeZero.pos N)
  rw [← mod_X_pow_sub_one_eq_of_natDegree_lt hlt, mod_X_pow_sub_one_eq_iff]
  have hm : (X : (ZMod 2)[X]) ^ m = X ^ (m % N) * (X ^ N) ^ (m / N) := by
    conv_lhs => rw [← Nat.mod_add_div m N]
    rw [pow_add, pow_mul]
  exact (show (X : (ZMod 2)[X]) ^ m - X ^ (m % N) =
      X ^ (m % N) * ((X ^ N) ^ (m / N) - 1 ^ (m / N)) by rw [hm, one_pow]; ring) ▸
    dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ N) 1 (m / N)) _

private lemma finEquiv_symm_val {N : ℕ} [NeZero N] (i : Fin N) :
    ((ZMod.finEquiv N).toEquiv i : ZMod N).val = (i : ℕ) := by
  rcases N with _ | n <;> [exact absurd rfl (NeZero.ne 0); rfl]

private lemma val_finEquiv_symm {N : ℕ} [NeZero N] (z : ZMod N) :
    (((ZMod.finEquiv N).toEquiv.symm z : Fin N) : ℕ) = z.val := by
  rcases N with _ | n <;> [exact absurd rfl (NeZero.ne 0); rfl]

private lemma cyclicShift_pow_X_pow_mul_mod {N : ℕ} [NeZero N] (m : ℕ) (v : Fin N → ZMod 2) :
    codewordToPoly (((cyclicShift (ZMod 2) N) ^ m) v) =
      (X ^ m * codewordToPoly v) % (X ^ N - 1) := by
  induction m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_mul]
    exact (mod_X_pow_sub_one_eq_of_natDegree_lt (natDegree_codewordToPoly_lt v)).symm
  | succ m ih =>
    have hX : ∀ u : Fin N → ZMod 2,
        codewordToPoly (cyclicShift (ZMod 2) N u) = (X * codewordToPoly u) % (X ^ N - 1) := by
      intro u; rw [codewordToPoly_cyclicShift]
      have hdeg : (X * codewordToPoly u -
          C (u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) * (X ^ N - 1)).natDegree < N := by
        rw [← codewordToPoly_cyclicShift]; exact natDegree_codewordToPoly_lt _
      rw [← mod_X_pow_sub_one_eq_of_natDegree_lt hdeg, mod_X_pow_sub_one_eq_iff]
      exact ⟨-C (u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩), by ring⟩
    rw [pow_succ', mul_apply_eq_comp, hX, ih, mul_mod_X_pow_sub_one, ← mul_assoc, ← pow_succ']

private lemma cyclicShift_pow_apply {N : ℕ} [NeZero N] (m : ℕ) (v : Fin N → ZMod 2) (i : Fin N) :
    ((cyclicShift (ZMod 2) N) ^ m) v i =
      v ((ZMod.finEquiv N).toEquiv.symm
        (((ZMod.finEquiv N).toEquiv i : ZMod N) - (m : ZMod N))) := by
  rcases N with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · induction m generalizing i with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, cyclicShift_apply, ih]; congr 2
      have hperm : ((cyclicShiftPerm (n + 1)).symm i : ℕ) = ((i : ℕ) + n) % (n + 1) := by
        simpa using cyclicShiftPerm_symm_apply_val (n := n + 1) i
      let a : ZMod (n + 1) := (cyclicShiftPerm (n + 1)).symm i
      let b : ZMod (n + 1) := i
      have ha_eq : a = b - 1 := by
        have ha1 : a = ((a.val : ℕ) : ZMod (n + 1)) := (ZMod.natCast_zmod_val a).symm
        have ha_val : a.val = ((i : ℕ) + n) % (n + 1) := hperm
        have hb1 : b = (((i : ℕ) : ℕ) : ZMod (n + 1)) := (ZMod.natCast_zmod_val b).symm
        have hn1 : ((n : ℕ) : ZMod (n + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
        rw [ha1, ha_val, ZMod.natCast_mod, Nat.cast_add, ← hb1]
        calc b + (n : ZMod (n + 1)) = b + ((n : ZMod (n + 1)) + 1) - 1 := by ring
          _ = b - 1 := by rw [hn1]; ring
      change a - (m : ZMod (n + 1)) = b - ((m + 1 : ℕ) : ZMod (n + 1))
      rw [ha_eq, Nat.cast_add, Nat.cast_one]; ring

private lemma polyCirculantMatrix_monomial_mulVec {N : ℕ} [NeZero N] (m : ℕ) (c : ZMod 2)
    (v : Fin N → ZMod 2) :
    polyCirculantMatrix N (monomial m c) *ᵥ v = c • (((cyclicShift (ZMod 2) N) ^ m) v) := by
  ext i
  have hmod : (monomial m c : (ZMod 2)[X]) % (X ^ N - 1) = monomial (m % N) c := by
    rw [← mod_X_pow_sub_one_eq_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_monomial_le _) (Nat.mod_lt m (NeZero.pos N))),
      mod_X_pow_sub_one_eq_iff, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      show C c * X ^ m - C c * X ^ (m % N) = C c * (X ^ m - X ^ (m % N)) by ring]
    exact dvd_mul_of_dvd_right ((X_pow_mod_X_pow_sub_one N m) ▸
      X_pow_sub_one_dvd_self_sub_mod (N := N) (X ^ m)) _
  simp only [Matrix.mulVec, dotProduct, polyCirculantMatrix_apply, polyCirculantVec_def, hmod,
    coeff_monomial, Finsupp.single_apply, Pi.smul_apply, smul_eq_mul, cyclicShift_pow_apply]
  rw [Finset.sum_eq_single ((ZMod.finEquiv N).toEquiv.symm
      (((ZMod.finEquiv N).toEquiv i : ZMod N) - (m : ZMod N)))
    (fun j _ hj ↦ by
      have hne : m % N ≠ (((ZMod.finEquiv N).toEquiv i : ZMod N) -
          (ZMod.finEquiv N).toEquiv j).val := by
        intro heq; apply hj; apply (ZMod.finEquiv N).toEquiv.injective; rw [Equiv.apply_symm_apply]
        have h1 : ((ZMod.finEquiv N).toEquiv i : ZMod N) -
            (ZMod.finEquiv N).toEquiv j = (m : ZMod N) := by
          rw [← ZMod.natCast_zmod_val (_ - _), ← heq, ZMod.natCast_mod]
        exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h1).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp

/-- Multiplying a vector `v : Fin N → ZMod 2` by `polyCirculantMatrix N f` corresponds under
`codewordToPoly` to multiplying `codewordToPoly v` by `f` modulo `X ^ N - 1`. -/
theorem codewordToPoly_polyCirculantMatrix_mulVec {N : ℕ} [NeZero N] (f : (ZMod 2)[X])
    (v : Fin N → ZMod 2) :
    codewordToPoly (polyCirculantMatrix N f *ᵥ v) = (f * codewordToPoly v) % (X ^ N - 1) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    have hadd : polyCirculantMatrix N (f₁ + f₂) =
        polyCirculantMatrix N f₁ + polyCirculantMatrix N f₂ := by
      ext i j; simp [polyCirculantMatrix_apply, polyCirculantVec_def, ← mod_add_mod_X_pow_sub_one]
    rw [hadd, Matrix.add_mulVec, map_add, ih₁, ih₂, mod_add_mod_X_pow_sub_one, add_mul]
  | monomial m c =>
    rw [polyCirculantMatrix_monomial_mulVec, map_smul, cyclicShift_pow_X_pow_mul_mod,
      ← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    have hdeg : (C c * ((X ^ m * codewordToPoly v) % (X ^ N - 1))).natDegree < N :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (mod_X_pow_sub_one_natDegree_lt _)
    rw [← mod_X_pow_sub_one_eq_of_natDegree_lt hdeg,
      mul_mod_X_pow_sub_one (C c) (X ^ m * codewordToPoly v), mul_assoc]

/-- `polyCirculantMatrix N` is multiplicative on `(ZMod 2)[X]`. -/
theorem polyCirculantMatrix_mul (N : ℕ) [NeZero N] (f₁ f₂ : (ZMod 2)[X]) :
    polyCirculantMatrix N (f₁ * f₂) = polyCirculantMatrix N f₁ * polyCirculantMatrix N f₂ := by
  ext i j
  have hvec : polyCirculantMatrix N (f₁ * f₂) *ᵥ Pi.single j 1 =
      (polyCirculantMatrix N f₁ * polyCirculantMatrix N f₂) *ᵥ Pi.single j 1 := by
    apply codewordToPoly_injective
    rw [← Matrix.mulVec_mulVec, codewordToPoly_polyCirculantMatrix_mulVec,
      codewordToPoly_polyCirculantMatrix_mulVec, codewordToPoly_polyCirculantMatrix_mulVec,
      mul_mod_X_pow_sub_one, mul_assoc]
  simpa [Matrix.mulVec_single, MulOpposite.op_one, one_smul] using congrFun hvec i

/-- Binary circulant matrices commute: `polyCirculantMatrix N a * polyCirculantMatrix N b =
polyCirculantMatrix N b * polyCirculantMatrix N a`. -/
theorem polyCirculantMatrix_comm (N : ℕ) [NeZero N] (a b : (ZMod 2)[X]) :
    polyCirculantMatrix N a * polyCirculantMatrix N b =
      polyCirculantMatrix N b * polyCirculantMatrix N a := by
  rw [← polyCirculantMatrix_mul, mul_comm a b, polyCirculantMatrix_mul]

/-- The column space of `polyCirculantMatrix N f` is the cyclic code generated by
`gcd(f, X ^ N - 1)`. -/
theorem range_polyCirculantMatrix_eq_cyclicCode {N : ℕ} [NeZero N] (f : (ZMod 2)[X]) :
    LinearMap.range (polyCirculantMatrix N f).mulVecLin =
      cyclicCodeOfGenPoly N (EuclideanDomain.gcd f (X ^ N - 1)) := by
  set g : (ZMod 2)[X] := EuclideanDomain.gcd f (X ^ N - 1)
  ext w; rw [LinearMap.mem_range, mem_cyclicCodeOfGenPoly]
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨polyToCodeword N
    ((EuclideanDomain.gcdA f (X ^ N - 1) * q) % (X ^ N - 1)), ?_⟩⟩
  · rintro ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, codewordToPoly_polyCirculantMatrix_mulVec,
      dvd_mod_X_pow_sub_one_iff (EuclideanDomain.gcd_dvd_right f (X ^ N - 1))]
    exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left f (X ^ N - 1)) _
  · apply codewordToPoly_injective
    rw [Matrix.mulVecLin_apply, codewordToPoly_polyCirculantMatrix_mulVec,
      codewordToPoly_polyToCodeword_of_natDegree_lt (mod_X_pow_sub_one_natDegree_lt _),
      mul_mod_X_pow_sub_one,
      (mod_X_pow_sub_one_eq_of_natDegree_lt (natDegree_codewordToPoly_lt w)).symm]
    dsimp only [g] at hq
    rw [mod_X_pow_sub_one_eq_iff, hq, EuclideanDomain.gcd_eq_gcd_ab f (X ^ N - 1)]
    exact ⟨-(EuclideanDomain.gcdB f (X ^ N - 1) * q), by ring⟩

/-- Transposing `polyCirculantMatrix N f` conjugates multiplication by the coordinate-reversal
permutation `coordRevPerm N`. -/
theorem polyCirculantMatrix_transpose_mulVec (N : ℕ) [NeZero N] (f : (ZMod 2)[X])
    (v : Fin N → ZMod 2) (i : Fin N) :
    ((polyCirculantMatrix N f)ᵀ *ᵥ v) i =
      (polyCirculantMatrix N f *ᵥ (v ∘ coordRevPerm N)) (coordRevPerm N i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, polyCirculantMatrix_apply,
    Function.comp_apply]
  symm; rw [← Equiv.sum_comp (coordRevPerm N)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coordRevPerm_def, Equiv.trans_apply, Equiv.neg_apply, Equiv.apply_symm_apply, neg_neg,
    Equiv.symm_apply_apply]
  rw [show -((ZMod.finEquiv N).toEquiv i : ZMod N) - -((ZMod.finEquiv N).toEquiv j : ZMod N) =
      ((ZMod.finEquiv N).toEquiv j : ZMod N) - ((ZMod.finEquiv N).toEquiv i : ZMod N) by ring]

private lemma isCoprime_X_of_eval_zero_ne_zero {p : (ZMod 2)[X]} (hp : p.eval 0 ≠ 0) :
    IsCoprime X p := by
  have hc0 : p.coeff 0 ≠ 0 := by simpa only [coeff_zero_eq_eval_zero] using hp
  have hc1 : p.coeff 0 = 1 := by
    rcases h : p.coeff 0 with ⟨_ | _ | k, hk⟩
    · exact absurd (h.trans (Fin.ext rfl)) hc0
    · rfl
    · simp at hk
  refine ⟨-p.divX, 1, ?_⟩
  have hdecomp := Polynomial.X_mul_divX_add p; rw [hc1, map_one] at hdecomp
  calc -p.divX * X + 1 * p = -p.divX * X + 1 * (X * p.divX + 1) := by rw [hdecomp]
    _ = 1 := by ring

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma X_pow_mul_codewordToPoly_coordRev_mod {N : ℕ} [NeZero N] (v : Fin N → ZMod 2) :
    (X ^ ((codewordToPoly v).natDegree + 1) * codewordToPoly (v ∘ coordRevPerm N)) % (X ^ N - 1) =
      (X * (codewordToPoly v).reverse) % (X ^ N - 1) := by
  set p := codewordToPoly v
  have hp_deg : p.natDegree < N := natDegree_codewordToPoly_lt v
  have hcw : codewordToPoly (v ∘ coordRevPerm N) =
      ∑ i : Fin N, monomial ((N - (i : ℕ)) % N) (p.coeff (i : ℕ)) := by
    rw [codewordToPoly_def]
    change ∑ i : Fin N, monomial (i : ℕ) ((v ∘ coordRevPerm N) i) = _
    rw [← Equiv.sum_comp (coordRevPerm N)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv : coordRevPerm N (coordRevPerm N i) = i := by rw [coordRevPerm_def]; simp
    change monomial ((coordRevPerm N i : Fin N) : ℕ) (v (coordRevPerm N (coordRevPerm N i))) = _
    rw [hinv, coeff_codewordToPoly]; congr 2
    simp only [coordRevPerm_def, Equiv.trans_apply, Equiv.neg_apply, val_finEquiv_symm]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · have hi_eq : i = 0 := Fin.ext hi0; simp [hi_eq]
    · have : NeZero ((ZMod.finEquiv N).toEquiv i : ZMod N) := ⟨fun hz ↦
        hi_pos.ne' (by simpa [finEquiv_symm_val] using congrArg ZMod.val hz)⟩
      rw [ZMod.val_neg_of_ne_zero, finEquiv_symm_val, Nat.mod_eq_of_lt (by omega)]
  have hrev_eq : p.reverse =
      ∑ i : Fin N, monomial (p.natDegree - (i : ℕ)) (p.coeff (i : ℕ)) := by
    ext k; rw [Polynomial.coeff_reverse, coeff_finset_sum_poly]
    simp only [coeff_monomial, Finsupp.single_apply]
    change p.coeff (if k ≤ p.natDegree then p.natDegree - k else k) = _
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨p.natDegree - k, by omega⟩
        (fun b _ hb ↦ by
          by_cases hle : (b : ℕ) ≤ p.natDegree
          · have hne : p.natDegree - (b : ℕ) ≠ k := fun h ↦ hb (Fin.ext (by dsimp; omega))
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hle)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [show p.natDegree - (p.natDegree - k) = k by omega]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      exact (Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ absurd (by omega) hk).symm
  rw [hcw, hrev_eq, Finset.mul_sum, Finset.mul_sum, mod_X_pow_sub_one_eq_iff,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  by_cases hi_gt : p.natDegree < (i : ℕ)
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt]
  · rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · simp only [hi0, tsub_zero, Nat.mod_self, pow_zero, mul_one]
      exact (show X ^ (p.natDegree + 1) * C (p.coeff 0) -
        X * (C (p.coeff 0) * X ^ p.natDegree) = 0 by rw [pow_succ']; ring) ▸ dvd_zero _
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hexp : (p.natDegree + 1) + (N - (i : ℕ)) = N + (1 + (p.natDegree - (i : ℕ))) := by omega
      set d := p.natDegree
      exact (show X ^ (d + 1) * (C (p.coeff (i : ℕ)) * X ^ (N - (i : ℕ))) -
          X * (C (p.coeff (i : ℕ)) * X ^ (d - (i : ℕ))) =
          (X ^ N - 1) * (X * (C (p.coeff (i : ℕ)) * X ^ (d - (i : ℕ)))) by
        rw [mul_left_comm (X ^ (d + 1)), ← pow_add, hexp, pow_add, pow_add, pow_one]; ring) ▸
        dvd_mul_right _ _

private lemma reverse_reverse_of_eval_zero_ne_zero {p : (ZMod 2)[X]} (hp : p.eval 0 ≠ 0) :
    p.reverse.reverse = p := by
  have hc0 : p.coeff 0 ≠ 0 := by simpa only [coeff_zero_eq_eval_zero] using hp
  have hdeg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
      Nat.sub_zero]
  ext k; rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg, revAt_invol]

/-- If `q(0) ≠ 0` and `g ∣ q.reverse` in `(ZMod 2)[X]`, then `g.reverse ∣ q`. -/
theorem dvd_reverse_of_reverse_dvd {g q : (ZMod 2)[X]}
    (hq : q.eval 0 ≠ 0) (h : g ∣ q.reverse) : g.reverse ∣ q := by
  obtain ⟨r, hr⟩ := h
  have hrev := congrArg Polynomial.reverse hr
  rw [reverse_reverse_of_eval_zero_ne_zero hq, Polynomial.reverse_mul_of_domain] at hrev
  exact ⟨r.reverse, hrev⟩

/-- For `g ∣ X ^ N - 1`, `g` divides the polynomial of `v ∘ coordRevPerm N` iff `g.reverse`
divides the polynomial of `v`. -/
theorem dvd_codewordToPoly_coordRev_iff {N : ℕ} [NeZero N] {g : (ZMod 2)[X]}
    (hg : g ∣ X ^ N - 1) (v : Fin N → ZMod 2) :
    g ∣ codewordToPoly (v ∘ coordRevPerm N) ↔ g.reverse ∣ codewordToPoly v := by
  have hg_eval0 : g.eval 0 ≠ 0 := eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  have hgrev_dvd : g.reverse ∣ X ^ N - 1 := by
    refine dvd_reverse_of_reverse_dvd
      (eval_zero_ne_zero_of_dvd_X_pow_sub_one (dvd_refl _)) ?_
    rw [reverse_X_pow_sub_one, dvd_neg]; exact hg
  have hcop_g : IsCoprime g X := (isCoprime_X_of_eval_zero_ne_zero hg_eval0).symm
  have hcop_grev : IsCoprime g.reverse X :=
    (isCoprime_X_of_eval_zero_ne_zero (eval_zero_ne_zero_of_dvd_X_pow_sub_one hgrev_dvd)).symm
  set p := codewordToPoly v
  have hmod_iff : g ∣ X ^ (p.natDegree + 1) * codewordToPoly (v ∘ coordRevPerm N) ↔
      g ∣ X * p.reverse := by
    rw [← dvd_mod_X_pow_sub_one_iff hg, X_pow_mul_codewordToPoly_coordRev_mod,
      dvd_mod_X_pow_sub_one_iff hg]
  rw [show g ∣ codewordToPoly (v ∘ coordRevPerm N) ↔ g ∣ p.reverse from ⟨
    fun h ↦ hcop_g.dvd_of_dvd_mul_left (hmod_iff.mp (dvd_mul_of_dvd_right h _)),
    fun h ↦ (@IsCoprime.pow_right _ _ _ _ (p.natDegree + 1) hcop_g).dvd_of_dvd_mul_left
      (hmod_iff.mpr (dvd_mul_of_dvd_right h _))⟩]
  by_cases hp0 : p = 0
  · simp [hp0]
  · obtain ⟨q, hp_eq, hq_ndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 (0 : ZMod 2)
    simp only [map_zero, sub_zero] at hp_eq hq_ndvd
    have hq_eval0 : q.eval 0 ≠ 0 := fun h ↦ hq_ndvd (by simpa using Polynomial.dvd_iff_isRoot.mpr h)
    rw [show p.reverse = q.reverse by rw [hp_eq, mul_comm, Polynomial.reverse_mul_X_pow], hp_eq]
    refine ⟨fun h ↦ dvd_mul_of_dvd_right (dvd_reverse_of_reverse_dvd hq_eval0 h) _,
      fun h ↦ ?_⟩
    obtain ⟨r, hr⟩ :=
      (@IsCoprime.pow_right _ _ _ _ (p.rootMultiplicity 0) hcop_grev).dvd_of_dvd_mul_left h
    have hrev := congrArg Polynomial.reverse hr
    rw [Polynomial.reverse_mul_of_domain, reverse_reverse_of_eval_zero_ne_zero hg_eval0] at hrev
    exact ⟨r.reverse, hrev⟩

end Papers.arxiv_2601_01137
