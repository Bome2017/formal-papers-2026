/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21102.BaseChange
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# Quadratic and Quartic Family Determinant Examples for Regular Denominators

This module formalizes the polynomial family examples in Section 4 (`sec:basechange`, Example 4.4)
and Section 5 (`sec:alg`, Example 5.4) of Caviglia and Goswami, *A Mayer-Vietoris calculus for
regular denominators* (`arXiv:2608.21102`, `paper.tex`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21102.quadQuotBasis`,
  `Papers.arxiv_2608_21102.toMatrix_mulModMap_quadFamily`,
  `Papers.arxiv_2608_21102.det_mulModMap_quadFamily`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_quadFamily`,
  `Papers.arxiv_2608_21102.quadFamily_originFiber_X_nilpotent`: explicit basis `(1, x)` for
  `k[t][x] ⧸ (x^2 - t)`, matrix `Matrix.of ![![0, t], ![1, 0]]`, determinant `-t`, Zariski open
  locus `U_I(x) = D(t)`, and nonzero nilpotent non-injective fiber behavior at `t = 0`.
* `Papers.arxiv_2608_21102.isCoprime_quad_shiftedQuad`,
  `Papers.arxiv_2608_21102.det_mulModMap_ratQuarticInter`,
  `Papers.arxiv_2608_21102.det_mulModMap_ratQuarticInter_eq_sub`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_ratQuad_inter_eq_basicOpen_mul`,
  `Papers.arxiv_2608_21102.ratLinearPrime_mem_fiberRegDenomLocus_inter_iff`: rank-four quotient
  determinant `(-t)(1 - t) = t^2 - t` and locus `D(t(t - 1))` over `ℚ[t]` deduced via the
  multiplicative Mayer–Vietoris determinant identity without constructing a `4 × 4` matrix.

## Source correspondence

* Section 4, Example 4.4 (`paper.tex:563-573`): `monic_X_sq_sub_C`, `quadQuotBasis`,
  `quadQuot_free`, `quadQuot_finite`, `toMatrix_mulModMap_quadQuot`, `det_mulModMap_quadQuot`,
  `projectiveDet_mulModMap_quadQuot`, `fiberRegDenomLocus_quadQuot`,
  `toMatrix_mulModMap_quadFamily`, `det_mulModMap_quadFamily`, `fiberRegDenomLocus_quadFamily`,
  `originPrime`, `originPrime_notMem_fiberRegDenomLocus_quadFamily`,
  `quadFamily_originFiber_X_nilpotent`, `quadFamily_det_baseChange_ne_zero_of_notMem`,
  `mem_fiberRegDenomLocus_quadFamily_of_X_notMem`.
* Section 5, Example 5.4 (`paper.tex:672-695`): `quad_sup_shiftedQuad_eq_top`,
  `isCoprime_quad_shiftedQuad`, `subsingleton_quot_quad_sup_shiftedQuad`,
  `quad_inf_shiftedQuad_eq_mul`, `quad_inf_shiftedQuad_eq_span_mul`, `quarticInterQuot_free`,
  `quarticInterQuot_finite`, `finrank_quarticInterQuot`, `det_mulModMap_ratQuad`,
  `det_mulModMap_ratShiftedQuad`, `det_mulModMap_ratQuadSup`, `det_mulModMap_ratQuarticInter`,
  `det_mulModMap_ratQuarticInter_eq_sub`, `fiberRegDenomLocus_ratQuad_inter_eq_basicOpen_inter`,
  `fiberRegDenomLocus_ratQuad_inter_eq_basicOpen_mul`, `fiberRegDenomLocus_ratQuarticInter_eq`,
  `ratLinearPrime`, `ratLinearPrime_mem_fiberRegDenomLocus_inter_iff`.
-/

namespace Papers.arxiv_2608_21102

section QuadraticFamilyExample

public section

open Polynomial TensorProduct

/-- For any `c : A`, the quadratic polynomial `X^2 - C c` in `A[X]` is monic. -/
theorem monic_X_sq_sub_C (A : Type*) [CommRing A] (c : A) : ((X : A[X]) ^ 2 - C c).Monic :=
  monic_X_pow_sub_C c (by decide)

private lemma natDegree_X_sq_sub_C {A : Type*} [CommRing A] [Nontrivial A] (c : A) :
    ((X : A[X]) ^ 2 - C c).natDegree = 2 := by
  simp

private noncomputable def quadQuotModHom {A : Type*} [CommRing A] (c : A) :
    (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) →ₗ[A] A[X] :=
  Submodule.liftQ ((Ideal.span {(X : A[X]) ^ 2 - C c}).restrictScalars A)
    (modByMonicHom ((X : A[X]) ^ 2 - C c)) fun _ hf ↦
      (mem_ker_modByMonic (monic_X_sq_sub_C A c)).mpr (Ideal.mem_span_singleton.mp hf)

private lemma modByMonic_X_sq_sub_C_eq {A : Type*} [CommRing A] [Nontrivial A] (c : A)
    (p : A[X]) :
    p %ₘ ((X : A[X]) ^ 2 - C c) =
      C ((p %ₘ ((X : A[X]) ^ 2 - C c)).coeff 0) +
        C ((p %ₘ ((X : A[X]) ^ 2 - C c)).coeff 1) * X := by
  set g : A[X] := X ^ 2 - C c
  have hg : g.Monic := monic_X_sq_sub_C A c
  have hdeg : (p %ₘ g).degree < ((2 : ℕ) : WithBot ℕ) := by
    calc
      (p %ₘ g).degree < g.degree := degree_modByMonic_lt p hg
      _ = (g.natDegree : WithBot ℕ) := degree_eq_natDegree hg.ne_zero
      _ = ((2 : ℕ) : WithBot ℕ) := by rw [natDegree_X_sq_sub_C]
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hlt : (p %ₘ g).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_add_left 2 n)
    rw [coeff_eq_zero_of_degree_lt hlt]
    simp

/-- Explicit `A`-basis `(1, x)` indexed by `Fin 2` for `A[X] ⧸ Ideal.span {X^2 - C c}`. -/
noncomputable def quadQuotBasis {A : Type*} [CommRing A] (c : A) :
    Module.Basis (Fin 2) A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) :=
  let g : A[X] := X ^ 2 - C c
  have hg : g.Monic := monic_X_sq_sub_C A c
  Module.Basis.ofEquivFun
    { toFun := fun q i ↦ (quadQuotModHom c q).coeff i.val
      invFun := fun v ↦ Ideal.Quotient.mk (Ideal.span {g}) (C (v 0) + C (v 1) * X)
      map_add' := fun q₁ q₂ ↦ funext fun i ↦ by
        simp only [map_add, coeff_add, Pi.add_apply]
      map_smul' := fun r q ↦ funext fun i ↦ by
        simp only [LinearMap.map_smul, Pi.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, smul_eq_mul]
      left_inv := fun q ↦ by
        nontriviality A
        induction q using Submodule.Quotient.induction_on with
        | H p =>
          change Ideal.Quotient.mk (Ideal.span {g})
              (C ((p %ₘ g).coeff 0) + C ((p %ₘ g).coeff 1) * X) =
            Ideal.Quotient.mk (Ideal.span {g}) p
          rw [← modByMonic_X_sq_sub_C_eq c p, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨-(p /ₘ g), ?_⟩
          have hdiv := modByMonic_add_div p ((X : A[X]) ^ 2 - C c)
          change p %ₘ ((X : A[X]) ^ 2 - C c) - p =
            ((X : A[X]) ^ 2 - C c) * -(p /ₘ ((X : A[X]) ^ 2 - C c))
          linear_combination hdiv
      right_inv := fun v ↦ funext fun i ↦ by
        nontriviality A
        change ((C (v 0) + C (v 1) * X) %ₘ g).coeff i.val = v i
        rw [(modByMonic_eq_self_iff hg).mpr]
        · fin_cases i <;> simp
        · rw [degree_eq_natDegree hg.ne_zero, natDegree_X_sq_sub_C]
          refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
          · exact lt_of_le_of_lt (degree_C_mul_X_le (v 1)) (WithBot.coe_lt_coe.mpr (by decide)) }

@[simp]
theorem quadQuotBasis_zero {A : Type*} [CommRing A] (c : A) : quadQuotBasis c 0 = 1 := by
  simp [quadQuotBasis, Module.Basis.coe_ofEquivFun]

@[simp]
theorem quadQuotBasis_one {A : Type*} [CommRing A] (c : A) :
    quadQuotBasis c 1 = Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2 - C c}) X := by
  simp [quadQuotBasis, Module.Basis.coe_ofEquivFun]

private lemma quadQuotBasis_repr_mk_C {A : Type*} [CommRing A] (c r : A) :
    (quadQuotBasis c).repr (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2 - C c}) (C r)) =
      Finsupp.equivFunOnFinite.symm ![r, 0] := by
  ext i
  nontriviality A
  have hg : ((X : A[X]) ^ 2 - C c).Monic := monic_X_sq_sub_C A c
  change (C r %ₘ ((X : A[X]) ^ 2 - C c)).coeff i.val = _
  rw [(modByMonic_eq_self_iff hg).mpr]
  · fin_cases i <;> simp
  · rw [degree_eq_natDegree hg.ne_zero, natDegree_X_sq_sub_C]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))

private lemma quadQuotBasis_repr_mk_X {A : Type*} [CommRing A] (c : A) :
    (quadQuotBasis c).repr (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2 - C c}) X) =
      Finsupp.equivFunOnFinite.symm ![0, 1] := by
  rw [← quadQuotBasis_one c, Module.Basis.repr_self]
  ext i
  fin_cases i <;> simp

/-- For any `c : A`, `A[X] ⧸ Ideal.span {X^2 - C c}` is a free `A`-module. -/
theorem quadQuot_free {A : Type*} [CommRing A] (c : A) :
    Module.Free A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) :=
  (monic_X_sq_sub_C A c).free_quotient

/-- For any `c : A`, `A[X] ⧸ Ideal.span {X^2 - C c}` is finitely generated over `A`. -/
theorem quadQuot_finite {A : Type*} [CommRing A] (c : A) :
    Module.Finite A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) :=
  (monic_X_sq_sub_C A c).finite_quotient

/-- In the basis `(1, x)` of `A[X] ⧸ Ideal.span {X^2 - C c}`, multiplication by `X` has matrix
`Matrix.of ![![0, c], ![1, 0]]`. -/
theorem toMatrix_mulModMap_quadQuot {A : Type*} [CommRing A] (c : A) :
    LinearMap.toMatrix (quadQuotBasis c) (quadQuotBasis c)
        ((mulModMap (Ideal.span {(X : A[X]) ^ 2 - C c}) X).restrictScalars A) =
      Matrix.of ![![0, c], ![1, 0]] := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases j
  · simp only [Fin.zero_eta, quadQuotBasis_zero, LinearMap.restrictScalars_apply]
    change ((quadQuotBasis c).repr
        (mulModMap (Ideal.span {(X : A[X]) ^ 2 - C c}) X (Submodule.Quotient.mk 1))) i = _
    rw [mulModMap_mk, mul_one]
    change ((quadQuotBasis c).repr
        (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2 - C c}) X)) i = _
    rw [quadQuotBasis_repr_mk_X]
    fin_cases i <;> simp
  · simp only [Fin.mk_one, quadQuotBasis_one, LinearMap.restrictScalars_apply]
    change ((quadQuotBasis c).repr
        (mulModMap (Ideal.span {(X : A[X]) ^ 2 - C c}) X (Submodule.Quotient.mk X))) i = _
    rw [mulModMap_mk, ← sq]
    have hsq : (Submodule.Quotient.mk (X ^ 2) : A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) =
        Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2 - C c}) (C c) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    rw [hsq, quadQuotBasis_repr_mk_C]
    fin_cases i <;> simp

/-- Multiplication by `X` on `A[X] ⧸ Ideal.span {X^2 - C c}` has `A`-linear determinant `-c`. -/
theorem det_mulModMap_quadQuot {A : Type*} [CommRing A] (c : A) :
    LinearMap.det ((mulModMap (Ideal.span {(X : A[X]) ^ 2 - C c}) X).restrictScalars A) = -c := by
  rw [← LinearMap.det_toMatrix (quadQuotBasis c), toMatrix_mulModMap_quadQuot,
    Matrix.det_fin_two_of]
  ring

/-- Projective determinant version of `det_mulModMap_quadQuot`. -/
theorem projectiveDet_mulModMap_quadQuot {A : Type*} [CommRing A] (c : A) :
    let _ : Module.Finite A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) := quadQuot_finite c
    let _ : Module.Free A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) := quadQuot_free c
    LinearMap.projectiveDet
        ((mulModMap (Ideal.span {(X : A[X]) ^ 2 - C c}) X).restrictScalars A) = -c := by
  let _ : Module.Finite A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) := quadQuot_finite c
  let _ : Module.Free A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2 - C c}) := quadQuot_free c
  rw [LinearMap.projectiveDet_eq_det, det_mulModMap_quadQuot]

private lemma basicOpen_neg_eq {A : Type*} [CommRing A] (a : A) :
    (PrimeSpectrum.basicOpen (-a) : Set (PrimeSpectrum A)) = PrimeSpectrum.basicOpen a := by
  ext p
  simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Ideal.neg_mem_iff]

/-- Over any base ring `A`, the fiberwise regular-denominator locus of `X` for
`Ideal.span {X^2 - C c} ⊆ A[X]` equals `D(c) ⊆ Spec(A)`. -/
theorem fiberRegDenomLocus_quadQuot (A : Type*) [CommRing A] (c : A) :
    fiberRegDenomLocus A (Ideal.span {(X : A[X]) ^ 2 - C c}) X =
      (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum A)) := by
  let _ := quadQuot_finite c
  let _ := quadQuot_free c
  rw [fiberRegDenomLocus_eq_basicOpen_det A, det_mulModMap_quadQuot, basicOpen_neg_eq]

/-- Over `A = k[t]` and `B = A[x]`, multiplication by `x` on `B ⧸ (x^2 - t)` has matrix
`Matrix.of ![![0, t], ![1, 0]]` in the basis `(1, x)`. -/
theorem toMatrix_mulModMap_quadFamily (k : Type*) [Field k] :
    LinearMap.toMatrix (quadQuotBasis (X : k[X])) (quadQuotBasis (X : k[X]))
        ((mulModMap (Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}) X).restrictScalars k[X]) =
      Matrix.of ![![0, (X : k[X])], ![1, 0]] :=
  toMatrix_mulModMap_quadQuot (X : k[X])

/-- Over `A = k[t]` and `B = A[x]`, multiplication by `x` on `B ⧸ (x^2 - t)` has determinant
`-t`. -/
theorem det_mulModMap_quadFamily (k : Type*) [Field k] :
    LinearMap.det
        ((mulModMap (Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}) X).restrictScalars k[X]) =
      -(X : k[X]) :=
  det_mulModMap_quadQuot (X : k[X])

/-- Over `A = k[t]` and `B = A[x]`, the fiberwise regular-denominator locus `U_I(x)` for
`I = (x^2 - t)` equals `D(t) ⊆ Spec(k[t])`. -/
theorem fiberRegDenomLocus_quadFamily (k : Type*) [Field k] :
    fiberRegDenomLocus k[X] (Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}) X =
      (PrimeSpectrum.basicOpen (X : k[X]) : Set (PrimeSpectrum k[X])) :=
  fiberRegDenomLocus_quadQuot k[X] (X : k[X])

/-- The prime ideal `(t) ∈ Spec(k[t])` corresponding to the origin fiber `t = 0`. -/
noncomputable def originPrime (k : Type*) [Field k] : PrimeSpectrum k[X] :=
  ⟨Ideal.span {(X : k[X])}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩

@[simp]
theorem originPrime_asIdeal (k : Type*) [Field k] :
    (originPrime k).asIdeal = Ideal.span {(X : k[X])} :=
  (rfl)

/-- The origin `t = 0` lies outside the fiberwise regular-denominator locus `U_I(x)`. -/
theorem originPrime_notMem_fiberRegDenomLocus_quadFamily (k : Type*) [Field k] :
    originPrime k ∉
      fiberRegDenomLocus k[X] (Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}) X := by
  rw [fiberRegDenomLocus_quadFamily]
  simp

/-- At the origin fiber `t = 0`, the class of `x ⊗ 1` in the fiber quotient ring is nonzero with
square `0`, and multiplication by `x ⊗ 1` is not injective. -/
theorem quadFamily_originFiber_X_nilpotent (k : Type*) [Field k] :
    let I : Ideal k[X][X] := Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}
    let κ := (originPrime k).asIdeal.ResidueField
    let f : k[X][X] →+* k[X][X] ⊗[k[X]] κ := Algebra.TensorProduct.includeLeftRingHom
    let xbar := Ideal.Quotient.mk (I.map f) ((X : k[X][X]) ⊗ₜ[k[X]] (1 : κ))
    xbar ≠ 0 ∧ xbar ^ 2 = 0 ∧
      ¬ Function.Injective (mulModMap (I.map f) ((X : k[X][X]) ⊗ₜ[k[X]] (1 : κ))) := by
  intro I κ f xbar
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have himg := congrArg (fiberQuotEquivTensorQuot (A := k[X]) κ I) hzero
    rw [map_zero, fiberQuotEquivTensorQuot_mk_tmul, ← quadQuotBasis_one (X : k[X])] at himg
    exact ((quadQuotBasis (X : k[X])).baseChange κ).ne_zero 1
      (by simpa [Module.Basis.baseChange_apply] using himg)
  · change (Ideal.Quotient.mk (I.map f) ((X : k[X][X]) ⊗ₜ[k[X]] (1 : κ))) ^ 2 = 0
    rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    have hmem : f ((X : k[X][X]) ^ 2 - C (X : k[X])) ∈ I.map f :=
      Ideal.mem_map_of_mem f (Ideal.mem_span_singleton_self _)
    have hrel : ((X : k[X][X]) ^ 2) ⊗ₜ[k[X]] (1 : κ) - (C (X : k[X]) : k[X][X]) ⊗ₜ[k[X]] (1 : κ) ∈
        I.map f := by
      rwa [map_sub, Algebra.TensorProduct.includeLeftRingHom_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply] at hmem
    have hC : (C (X : k[X]) : k[X][X]) ⊗ₜ[k[X]] (1 : κ) = 0 := by
      have hsmul : (C (X : k[X]) : k[X][X]) = (X : k[X]) • (1 : k[X][X]) := by
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]
      have hzero : algebraMap k[X] κ (X : k[X]) = 0 :=
        (Ideal.algebraMap_residueField_eq_zero (I := (originPrime k).asIdeal)).mpr
          (Ideal.mem_span_singleton_self _)
      rw [hsmul, smul_tmul, Algebra.smul_def, mul_one, hzero, tmul_zero]
    rw [hC, sub_zero] at hrel
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hrel
  · simpa only [mem_fiberRegDenomLocus_iff, mem_regDenomSet_iff] using
      originPrime_notMem_fiberRegDenomLocus_quadFamily k

/-- On every fiber `p ∈ Spec(k[t])` with `t ∉ p`, the base-changed multiplication endomorphism has
nonzero determinant in `κ(p)`. -/
theorem quadFamily_det_baseChange_ne_zero_of_notMem {k : Type*} [Field k]
    {p : PrimeSpectrum k[X]} (hp : (X : k[X]) ∉ p.asIdeal) :
    LinearMap.det
        ((((mulModMap (Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}) X).restrictScalars
          k[X]).baseChange p.asIdeal.ResidueField)) ≠ 0 := by
  let _ := quadQuot_finite (X : k[X])
  let _ := quadQuot_free (X : k[X])
  rw [LinearMap.det_baseChange, det_mulModMap_quadFamily, map_neg, neg_ne_zero]
  exact mt (Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal)).mp hp

/-- Every prime `p ∈ Spec(k[t])` with `t ∉ p` belongs to `U_I(x)`. -/
theorem mem_fiberRegDenomLocus_quadFamily_of_X_notMem {k : Type*} [Field k]
    {p : PrimeSpectrum k[X]} (hp : (X : k[X]) ∉ p.asIdeal) :
    p ∈ fiberRegDenomLocus k[X] (Ideal.span {(X : k[X][X]) ^ 2 - C (X : k[X])}) X := by
  rwa [fiberRegDenomLocus_quadFamily, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]

end

end QuadraticFamilyExample

section QuarticQuotientFromQuadraticsExample

public section

open Polynomial

private lemma shiftedQuad_eq_sub_C :
    ((X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1) = (X : ℚ[X][X]) ^ 2 - C ((X : ℚ[X]) - 1) := by
  rw [map_sub, map_one]
  ring

private lemma monic_shiftedQuad : ((X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1).Monic := by
  rw [shiftedQuad_eq_sub_C]
  exact monic_X_sq_sub_C ℚ[X] (X - 1)

/-- In `ℚ[t][x]`, the ideals `I = (x^2 - t)` and `J = (x^2 - t + 1)` are comaximal. -/
theorem quad_sup_shiftedQuad_eq_top :
    Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊔
      Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1} = ⊤ := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨-((X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])),
    Submodule.neg_mem _ (Ideal.mem_span_singleton_self _),
    (X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1, Ideal.mem_span_singleton_self _, by ring⟩

/-- Coprimality `IsCoprime I J` of `I = (x^2 - t)` and `J = (x^2 - t + 1)` in `ℚ[t][x]`. -/
theorem isCoprime_quad_shiftedQuad :
    IsCoprime
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])})
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) :=
  Ideal.isCoprime_iff_sup_eq.mpr quad_sup_shiftedQuad_eq_top

/-- Because `I` and `J` are comaximal in `ℚ[t][x]`, the quotient `ℚ[t][x] ⧸ (I ⊔ J)` is zero. -/
theorem subsingleton_quot_quad_sup_shiftedQuad :
    Subsingleton (ℚ[X][X] ⧸
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊔
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1})) :=
  Submodule.Quotient.subsingleton_iff.mpr quad_sup_shiftedQuad_eq_top

/-- Comaximality identifies `I ⊓ J` with the ideal product `I * J`. -/
theorem quad_inf_shiftedQuad_eq_mul :
    Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1} =
      Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} *
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1} :=
  (Ideal.mul_eq_inf_of_isCoprime isCoprime_quad_shiftedQuad).symm

/-- For `I = (x^2 - t)` and `J = (x^2 - t + 1)`, `I ⊓ J = ((x^2 - t)(x^2 - t + 1))`. -/
theorem quad_inf_shiftedQuad_eq_span_mul :
    Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1} =
      Ideal.span {((X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])) *
        ((X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1)} := by
  rw [quad_inf_shiftedQuad_eq_mul, Ideal.span_singleton_mul_span_singleton]

private noncomputable def quarticInterEquivProd :
    (ℚ[X][X] ⧸
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1})) ≃ₗ[ℚ[X]]
      (ℚ[X][X] ⧸ Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])}) ×
        (ℚ[X][X] ⧸ Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) :=
  LinearEquiv.ofBijective
    ((mvIncl (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])})
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1})).restrictScalars ℚ[X])
    ⟨mvIncl_injective _ _, fun y ↦ by
      let _ := subsingleton_quot_quad_sup_shiftedQuad
      have hker : y ∈ LinearMap.ker (mvProj _ _) :=
        LinearMap.mem_ker.mpr (Subsingleton.elim _ 0)
      rw [← range_mvIncl_eq_ker_mvProj] at hker
      exact hker⟩

/-- The intersection quotient `ℚ[t][x] ⧸ (I ⊓ J)` is a free `ℚ[t]`-module. -/
theorem quarticInterQuot_free :
    Module.Free ℚ[X] (ℚ[X][X] ⧸
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1})) := by
  let _ := quadQuot_free (X : ℚ[X])
  let _ := monic_shiftedQuad.free_quotient
  exact Module.Free.of_equiv quarticInterEquivProd.symm

/-- The intersection quotient `ℚ[t][x] ⧸ (I ⊓ J)` is finitely generated over `ℚ[t]`. -/
theorem quarticInterQuot_finite :
    Module.Finite ℚ[X] (ℚ[X][X] ⧸
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1})) := by
  let _ := quadQuot_finite (X : ℚ[X])
  let _ := monic_shiftedQuad.finite_quotient
  exact Module.Finite.equiv quarticInterEquivProd.symm

/-- The intersection quotient `ℚ[t][x] ⧸ (I ⊓ J)` has rank `4` over `ℚ[t]`. -/
theorem finrank_quarticInterQuot :
    Module.finrank ℚ[X] (ℚ[X][X] ⧸
      (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
        Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1})) = 4 := by
  let _ := quadQuot_free (X : ℚ[X])
  let _ := quadQuot_finite (X : ℚ[X])
  let _ := monic_shiftedQuad.free_quotient
  let _ := monic_shiftedQuad.finite_quotient
  rw [quarticInterEquivProd.finrank_eq, Module.finrank_prod,
    Module.finrank_eq_card_basis (quadQuotBasis (X : ℚ[X])), Fintype.card_fin]
  have hJ : Module.finrank ℚ[X]
      (ℚ[X][X] ⧸ Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) = 2 := by
    rw [shiftedQuad_eq_sub_C, Module.finrank_eq_card_basis (quadQuotBasis ((X : ℚ[X]) - 1)),
      Fintype.card_fin]
  rw [hJ]

/-- Over `R = ℚ[t]`, multiplication by `x` on `R[x] ⧸ (x^2 - t)` has determinant `-t`. -/
theorem det_mulModMap_ratQuad :
    LinearMap.det
        ((mulModMap (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])}) X).restrictScalars ℚ[X]) =
      -(X : ℚ[X]) :=
  det_mulModMap_quadQuot (X : ℚ[X])

/-- Over `R = ℚ[t]`, multiplication by `x` on `R[x] ⧸ (x^2 - t + 1)` has determinant `1 - t`. -/
theorem det_mulModMap_ratShiftedQuad :
    LinearMap.det
        ((mulModMap (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X).restrictScalars ℚ[X]) =
      1 - (X : ℚ[X]) := by
  rw [shiftedQuad_eq_sub_C, det_mulModMap_quadQuot]
  ring

/-- Over `R = ℚ[t]`, multiplication by `x` on the zero quotient `R[x] ⧸ (I ⊔ J)` has determinant
`1`. -/
theorem det_mulModMap_ratQuadSup :
    LinearMap.det
        ((mulModMap
          (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊔
            Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X).restrictScalars ℚ[X]) = 1 := by
  let _ := subsingleton_quot_quad_sup_shiftedQuad
  exact LinearMap.det_eq_one_of_subsingleton _

/-- Recovering the multiplication determinant `(-t)(1 - t)` on the rank-four quotient
`ℚ[t][x] ⧸ (I ⊓ J)` from the multiplicative Mayer–Vietoris determinant identity without
constructing a `4 × 4` matrix. -/
theorem det_mulModMap_ratQuarticInter :
    LinearMap.det
        ((mulModMap
          (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
            Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X).restrictScalars ℚ[X]) =
      (-(X : ℚ[X])) * (1 - (X : ℚ[X])) := by
  let _ := quadQuot_finite (X : ℚ[X])
  let _ := quadQuot_free (X : ℚ[X])
  let _ := monic_shiftedQuad.finite_quotient
  let _ := monic_shiftedQuad.free_quotient
  let _ := quarticInterQuot_finite
  let _ := quarticInterQuot_free
  let _ := subsingleton_quot_quad_sup_shiftedQuad
  have hmul := det_mulModMap_mul_eq ℚ[X]
    (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])})
    (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) (X : ℚ[X][X])
  rw [det_mulModMap_ratQuad, det_mulModMap_ratShiftedQuad, det_mulModMap_ratQuadSup, mul_one]
    at hmul
  exact hmul.symm

/-- Expanded polynomial form `t^2 - t` of the multiplication determinant on `ℚ[t][x] ⧸ (I ⊓ J)`. -/
theorem det_mulModMap_ratQuarticInter_eq_sub :
    LinearMap.det
        ((mulModMap
          (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
            Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X).restrictScalars ℚ[X]) =
      (X : ℚ[X]) ^ 2 - (X : ℚ[X]) := by
  rw [det_mulModMap_ratQuarticInter]
  ring

/-- The intersection `U_I(x) ∩ U_J(x)` over `Spec(ℚ[t])` equals `D(t) ∩ D(1 - t)`. -/
theorem fiberRegDenomLocus_ratQuad_inter_eq_basicOpen_inter :
    fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])}) X ∩
        fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X =
      (PrimeSpectrum.basicOpen (X : ℚ[X]) : Set (PrimeSpectrum ℚ[X])) ∩
        PrimeSpectrum.basicOpen (1 - (X : ℚ[X])) := by
  have hJ : fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X =
      (PrimeSpectrum.basicOpen (1 - (X : ℚ[X])) : Set (PrimeSpectrum ℚ[X])) := by
    rw [shiftedQuad_eq_sub_C, fiberRegDenomLocus_quadQuot, ← basicOpen_neg_eq,
      show -((X : ℚ[X]) - 1) = 1 - (X : ℚ[X]) by ring]
  rw [fiberRegDenomLocus_quadQuot, hJ]

/-- Over `Spec(ℚ[t])`, the common fiberwise regular-denominator locus `U_I(x) ∩ U_J(x)` equals
`D(t(t - 1))`. -/
theorem fiberRegDenomLocus_ratQuad_inter_eq_basicOpen_mul :
    fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])}) X ∩
        fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X =
      (PrimeSpectrum.basicOpen ((X : ℚ[X]) * ((X : ℚ[X]) - 1)) : Set (PrimeSpectrum ℚ[X])) := by
  let _ := quadQuot_finite (X : ℚ[X])
  let _ := quadQuot_free (X : ℚ[X])
  let _ := monic_shiftedQuad.finite_quotient
  let _ := monic_shiftedQuad.free_quotient
  let _ := quarticInterQuot_finite
  let _ := quarticInterQuot_free
  let _ := subsingleton_quot_quad_sup_shiftedQuad
  rw [fiberRegDenomLocus_inter_eq ℚ[X], fiberRegDenomLocus_eq_basicOpen_det ℚ[X],
    fiberRegDenomLocus_eq_basicOpen_det ℚ[X], det_mulModMap_ratQuarticInter_eq_sub,
    det_mulModMap_ratQuadSup, PrimeSpectrum.basicOpen_one, TopologicalSpace.Opens.coe_top,
    Set.inter_univ, show (X : ℚ[X]) ^ 2 - (X : ℚ[X]) = (X : ℚ[X]) * ((X : ℚ[X]) - 1) by ring]

/-- Because `U_{I ⊔ J}(x) = Spec(ℚ[t])`, the rank-four locus `U_{I ⊓ J}(x)` equals `D(t(t - 1))`. -/
theorem fiberRegDenomLocus_ratQuarticInter_eq :
    fiberRegDenomLocus ℚ[X]
        (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])} ⊓
          Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X =
      (PrimeSpectrum.basicOpen ((X : ℚ[X]) * ((X : ℚ[X]) - 1)) : Set (PrimeSpectrum ℚ[X])) := by
  let _ := quarticInterQuot_finite
  let _ := quarticInterQuot_free
  rw [fiberRegDenomLocus_eq_basicOpen_det ℚ[X], det_mulModMap_ratQuarticInter_eq_sub,
    show (X : ℚ[X]) ^ 2 - (X : ℚ[X]) = (X : ℚ[X]) * ((X : ℚ[X]) - 1) by ring]

/-- The closed point `(t - c) ∈ Spec(ℚ[t])` attached to a rational parameter `c : ℚ`. -/
noncomputable def ratLinearPrime (c : ℚ) : PrimeSpectrum ℚ[X] :=
  ⟨Ideal.span {(X : ℚ[X]) - C c},
    (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).mpr (prime_X_sub_C c)⟩

@[simp]
theorem ratLinearPrime_asIdeal (c : ℚ) :
    (ratLinearPrime c).asIdeal = Ideal.span {(X : ℚ[X]) - C c} := (rfl)

/-- Along rational fibers `t = c`, the exceptional parameters outside `U_I(x) ∩ U_J(x)` are
precisely `c = 0` and `c = 1`. -/
theorem ratLinearPrime_mem_fiberRegDenomLocus_inter_iff (c : ℚ) :
    ratLinearPrime c ∈
        fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X])}) X ∩
          fiberRegDenomLocus ℚ[X] (Ideal.span {(X : ℚ[X][X]) ^ 2 - C (X : ℚ[X]) + 1}) X ↔
      c ≠ 0 ∧ c ≠ 1 := by
  rw [fiberRegDenomLocus_ratQuad_inter_eq_basicOpen_mul, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen, ratLinearPrime_asIdeal, Ideal.mem_span_singleton,
    dvd_iff_isRoot, IsRoot.def, eval_mul, eval_sub, eval_X, eval_one, mul_eq_zero, sub_eq_zero,
    not_or]

end

end QuarticQuotientFromQuadraticsExample

end Papers.arxiv_2608_21102
