module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, Marcelo Veloso, "On isotropy
   group of locally finite derivations on $\mathbb{K}[X,Y]$", arXiv:2603.23709 (v1),
   https://arxiv.org/abs/2603.23709v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocallyFiniteDerivation.Basic
public import PaperLib.RingTheory.LocallyFiniteDerivation.Exp
public import PaperLib.RingTheory.LocallyFiniteDerivation.Isotropy
public import PaperLib.RingTheory.LocallyFiniteDerivation.Jordan
public import PaperLib.RingTheory.LocallyFiniteDerivation.JordanAut
public import PaperLib.RingTheory.LocallyFiniteDerivation.NontrivialIsotropy
public import PaperLib.RingTheory.LocallyFiniteDerivation.Plane
public import PaperLib.RingTheory.LocallyFiniteDerivation.PlaneAut

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Locally Finite Derivations, Plane Automorphisms, and Exponentials

Section 2 (and univariate normal forms) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
bridged to `PaperLib.RingTheory.LocallyFiniteDerivation` inside `Papers.arxiv_2603_23709`:

- **Definitions & Closure**: `Derivation.IsLocallyFinite`, `AlgEquiv.IsLocallyFinite`,
  `Derivation.IsLocallyNilpotent`, `Derivation.IsSemisimple`, `Derivation.isotropySubgroup`,
  `AlgEquiv.isotropySubgroup`, Jordan decompositions (`Derivation.lfSemisimplePart`,
  `AlgEquiv.lfSemisimplePart`), and complex exponential map `Derivation.exp`.
- **Univariate classification**: every locally finite derivation on `K[X]` has the form
  `(a X + b) ∂/∂X` (`isLocallyFinite_derivation_eq_affine`).
- **Two-variable classification (`Lemma \ref{lfdclas}`)**:
  `isLocallyFinite_plane_classification_paper` recovers the compiled 4-case list (with `1 ≤ m`
  in item `(3)`) from `Derivation.isLocallyFinite_plane_classification`.
- **Bivariate helpers & `2 × 2` Jordan normal form**: canonical `K`-algebra isomorphism
  `MvPolynomial (Fin 2) K ≃ₐ[K] (K[X])[X]` (`bivarEquiv`), partial derivative correspondences,
  univariate polynomial ODE lemmas, and explicit `2 × 2` Jordan conjugation (`linearDeriv`,
  `linearDeriv_exists_conj_jordan`, `linearAut`, `linearAut_exists_conj_jordan`).

## Main declarations

- `Papers.arxiv_2603_23709.isLocallyFinite_derivation_eq_affine`
- `Papers.arxiv_2603_23709.isLocallyFinite_plane_classification_paper`
- `Papers.arxiv_2603_23709.bivarEquiv`
- `Papers.arxiv_2603_23709.linearDeriv`
- `Papers.arxiv_2603_23709.linearDeriv_exists_conj_jordan`
- `Papers.arxiv_2603_23709.linearAut`
- `Papers.arxiv_2603_23709.linearAut_exists_conj_jordan`

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

section Univariate

open Polynomial

private lemma eq_add_smul_X_of_natDegree_le_one {K : Type*} [Field K] {f : K[X]}
    (hf : f.natDegree ≤ 1) :
    ∃ a b : K, f = C a * X + C b := by
  refine ⟨f.coeff 1, f.coeff 0, ?_⟩
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 2)]

/-- On the univariate polynomial ring `K[X]` over a characteristic-zero field, every locally
finite `K`-derivation has the form `(a X + b) • derivative'` for some `a, b : K`. -/
theorem isLocallyFinite_derivation_eq_affine {K : Type*} [Field K] [CharZero K]
    (D : Derivation K K[X] K[X]) (hD : D.IsLocallyFinite) :
    ∃ a b : K, D = (C a * X + C b) • (derivative' : Derivation K K[X] K[X]) := by
  classical
  have hD_eq : D = D X • (derivative' : Derivation K K[X] K[X]) := by
    apply Derivation.ext
    intro p
    have hp : Polynomial.aeval (Polynomial.X : K[X]) p = p :=
      AlgHom.congr_fun (Polynomial.aeval_X_left (R := K)) p
    rw [smul_apply, smul_eq_mul, mul_comm (D X), ← smul_eq_mul (a := derivative' p)]
    conv_lhs => rw [← hp]
    rw [Derivation.map_aeval]
    have hpd : Polynomial.aeval (Polynomial.X : K[X]) (Polynomial.derivative p) = derivative' p :=
      AlgHom.congr_fun (Polynomial.aeval_X_left (R := K)) (Polynomial.derivative p)
    rw [hpd, smul_eq_mul]
  suffices hdeg : (D X).natDegree ≤ 1 by
    obtain ⟨a, b, hab⟩ := eq_add_smul_X_of_natDegree_le_one hdeg
    exact ⟨a, b, by rw [hD_eq, hab]⟩
  by_contra hlt
  have hd : 2 ≤ (D X).natDegree := by omega
  set f : K[X] := D X
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hd
  have hiter : ∀ n : ℕ, ∃ g : K[X], g ≠ 0 ∧ (⇑D)^[n] X = g ∧
      g.natDegree = n * (f.natDegree - 1) + 1 := by
    intro n
    induction n with
    | zero => exact ⟨X, X_ne_zero, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg0, hgn, hgdeg⟩ := ih
      have hg_pos : 1 ≤ g.natDegree := by rw [hgdeg]; omega
      have hgp0 : g.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
      refine ⟨f * g.derivative, mul_ne_zero hf0 hgp0, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hgn]
        have hDg : D g = f * g.derivative := by
          have := DFunLike.congr_fun hD_eq g
          simpa [smul_eq_mul, mul_comm] using this
        exact hDg
      · rw [natDegree_mul hf0 hgp0, natDegree_derivative g, hgdeg, Nat.add_sub_cancel,
          Nat.succ_mul]
        omega
  have : Module.Finite K (D.orbitSubmodule X) := hD X
  rw [Derivation.isLocallyFinite_iff_exists_monic_aeval_eq_zero] at hD
  obtain ⟨P, hP_monic, hP_eval⟩ := hD X
  set N := P.natDegree
  have hsum : Polynomial.aeval D.toLinearMap P X =
      (⇑D)^[N] X + ∑ i ∈ Finset.range N, P.coeff i • (⇑D)^[i] X := by
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ,
        hP_monic.coeff_natDegree, C_1, one_mul]
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      _root_.pow_apply_eq_iterate, add_comm]
    rfl
  rw [hsum] at hP_eval
  obtain ⟨gN, hgN0, hgN_eq, hgN_deg⟩ := hiter N
  have hlt_sum : (∑ i ∈ Finset.range N, P.coeff i • (⇑D)^[i] X).natDegree < gN.natDegree := by
    by_cases hN0 : N = 0
    · simp only [hN0, Finset.range_zero, Finset.sum_empty, natDegree_zero]
      rw [hgN_deg]; omega
    · refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by rw [hgN_deg]; omega, fun i hi ↦ ?_⟩
      have hiN : i < N := Finset.mem_range.mp hi
      obtain ⟨gi, _, hgi_eq, hgi_deg⟩ := hiter i
      change (P.coeff i • (⇑D)^[i] X).natDegree < gN.natDegree
      rw [hgi_eq]
      refine lt_of_le_of_lt (natDegree_smul_le _ _) ?_
      rw [hgi_deg, hgN_deg]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hiN (by omega)) 1
  have hlead_eq : (⇑D)^[N] X = -(∑ i ∈ Finset.range N, P.coeff i • (⇑D)^[i] X) :=
    eq_neg_of_add_eq_zero_left hP_eval
  have hdeg_eq := congrArg natDegree hlead_eq
  rw [hgN_eq, natDegree_neg] at hdeg_eq
  omega

end Univariate

section BivariateClassification

open MvPolynomial

/-- Van den Essen's classification of nonzero locally finite derivations on `K[X_0, X_1]`
(`Lemma \ref{lfdclas}`): every nonzero locally finite `K`-derivation conjugates to one of the
four normal forms with `m ≥ 1` in item `(3)`. This follows immediately from
`Derivation.isLocallyFinite_plane_classification`, where `m ≥ 2` is established in `(3)`. -/
theorem isLocallyFinite_plane_classification_paper {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hD : D.IsLocallyFinite) (hD0 : D ≠ 0) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      let D' := D.conjAlgEquiv φ
      (∃ f : K[X], f ≠ 0 ∧
        D' = Polynomial.aeval (R := K) (MvPolynomial.X (R := K) (0 : Fin 2)) f •
          MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ b : K, b ≠ 0 ∧
        D' = MvPolynomial.pderiv (0 : Fin 2) +
          (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ (a : K) (m : ℕ), a ≠ 0 ∧ 1 ≤ m ∧
        D' = (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
          (C (a * (m : K)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
            MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ a b c d : K,
        D' = (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
          (C c * X (0 : Fin 2) + C d * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)) := by
  obtain ⟨φ, h1 | h2 | h3 | h4⟩ := Derivation.isLocallyFinite_plane_classification D hD hD0
  · exact ⟨φ, Or.inl h1⟩
  · exact ⟨φ, Or.inr (Or.inl h2)⟩
  · rcases h3 with ⟨a, m, ha, hm, hD'⟩
    exact ⟨φ, Or.inr (Or.inr (Or.inl ⟨a, m, ha, le_trans (by decide) hm, hD'⟩))⟩
  · exact ⟨φ, Or.inr (Or.inr (Or.inr h4))⟩

end BivariateClassification

section BivariateEquiv

open MvPolynomial

/-- Canonical `K`-algebra isomorphism `K[X_0] ≃ₐ[K] K[X]`. -/
noncomputable def mvFinOneEquiv (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.X])
    (Polynomial.aeval (R := K) (MvPolynomial.X 0))
    (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)

@[simp]
theorem mvFinOneEquiv_X_zero (K : Type*) [CommSemiring K] :
    mvFinOneEquiv K (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by
  simp [mvFinOneEquiv]

@[simp]
theorem mvFinOneEquiv_symm_X (K : Type*) [CommSemiring K] :
    (mvFinOneEquiv K).symm Polynomial.X = MvPolynomial.X (0 : Fin 1) := by
  simp [mvFinOneEquiv]

/-- Functorial `K`-algebra isomorphism `A[X] ≃ₐ[K] B[X]` induced by `e : A ≃ₐ[K] B`. -/
noncomputable def polyMapAlgEquiv {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    A[X] ≃ₐ[K] B[X] :=
  AlgEquiv.ofAlgHom
    (Polynomial.mapAlgHom e.toAlgHom)
    (Polynomial.mapAlgHom e.symm.toAlgHom)
    (AlgHom.ext fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, map_add] at hp hq ⊢
        rw [hp, hq]
      | monomial n a =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.coe_mapAlgHom,
          Polynomial.map_C, Polynomial.map_X, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
          AlgEquiv.apply_symm_apply])
    (AlgHom.ext fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, map_add] at hp hq ⊢
        rw [hp, hq]
      | monomial n a =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.coe_mapAlgHom,
          Polynomial.map_C, Polynomial.map_X, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
          AlgEquiv.symm_apply_apply])

@[simp]
theorem polyMapAlgEquiv_C {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (a : A) :
    polyMapAlgEquiv e (Polynomial.C a) = Polynomial.C (e a) := by
  simp [polyMapAlgEquiv]

@[simp]
theorem polyMapAlgEquiv_X {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    polyMapAlgEquiv e Polynomial.X = Polynomial.X := by
  simp [polyMapAlgEquiv]

/-- Canonical `K`-algebra isomorphism `K[X_0, X_1] ≃ₐ[K] (K[X])[X]` viewing bivariate
polynomials as univariate polynomials in `Y = X_1` with coefficients in `K[X_0]`. -/
noncomputable def bivarEquiv (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] (K[X])[X] :=
  let eSwap : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  let eSucc : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    MvPolynomial.finSuccEquiv K 1
  (eSwap.trans eSucc).trans (polyMapAlgEquiv (K := K) (mvFinOneEquiv K))

@[simp]
theorem bivarEquiv_X_zero (K : Type*) [CommSemiring K] :
    bivarEquiv K (X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
  change polyMapAlgEquiv (K := K) (mvFinOneEquiv K)
    ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
      (X (0 : Fin 2)))) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
  change polyMapAlgEquiv (K := K) (mvFinOneEquiv K)
    ((MvPolynomial.finSuccEquiv K 1) (X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, polyMapAlgEquiv_C, mvFinOneEquiv_X_zero]

@[simp]
theorem bivarEquiv_X_one (K : Type*) [CommSemiring K] :
    bivarEquiv K (X (1 : Fin 2)) = Polynomial.X := by
  change polyMapAlgEquiv (K := K) (mvFinOneEquiv K)
    ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
      (X (1 : Fin 2)))) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right]
  change polyMapAlgEquiv (K := K) (mvFinOneEquiv K)
    ((MvPolynomial.finSuccEquiv K 1) (X (0 : Fin 2))) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, polyMapAlgEquiv_X]

@[simp]
theorem bivarEquiv_C (K : Type*) [CommSemiring K] (r : K) :
    bivarEquiv K (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

theorem bivarEquiv_C_mul (K : Type*) [CommSemiring K] (r : K) (p : MvPolynomial (Fin 2) K) :
    bivarEquiv K (MvPolynomial.C r * p) = Polynomial.C (Polynomial.C r) * bivarEquiv K p := by
  rw [map_mul, bivarEquiv_C]

@[simp]
theorem bivarEquiv_symm_X (K : Type*) [CommSemiring K] :
    (bivarEquiv K).symm Polynomial.X = X (1 : Fin 2) :=
  (bivarEquiv K).injective (by simp)

@[simp]
theorem bivarEquiv_symm_C (K : Type*) [CommSemiring K] (p : K[X]) :
    (bivarEquiv K).symm (Polynomial.C p) = Polynomial.aeval (R := K) (X (0 : Fin 2)) p := by
  apply (bivarEquiv K).injective
  rw [(bivarEquiv K).apply_symm_apply, ← Polynomial.aeval_algHom_apply, bivarEquiv_X_zero]
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl

@[simp]
theorem bivarEquiv_symm_C_mul_X_pow (K : Type*) [CommSemiring K] (p : K[X]) (n : ℕ) :
    (bivarEquiv K).symm (Polynomial.C p * Polynomial.X ^ n) =
      Polynomial.aeval (R := K) (X (0 : Fin 2)) p * X (1 : Fin 2) ^ n := by
  rw [map_mul, map_pow, bivarEquiv_symm_C, bivarEquiv_symm_X]

@[simp]
theorem bivarEquiv_aeval_X_zero (K : Type*) [CommSemiring K] (p : K[X]) :
    bivarEquiv K (Polynomial.aeval (R := K) (X (0 : Fin 2)) p) = Polynomial.C p := by
  rw [← bivarEquiv_symm_C, (bivarEquiv K).apply_symm_apply]

/-- `pderiv 0` shifts coefficients in `(K[X])[X]` via `Polynomial.derivative` on each `Y^n` term. -/
theorem coeff_bivarEquiv_pderiv_zero {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K)
    (n : ℕ) :
    (bivarEquiv K (pderiv 0 p)).coeff n = ((bivarEquiv K p).coeff n).derivative := by
  have hp : p = (bivarEquiv K).symm (bivarEquiv K p) := ((bivarEquiv K).symm_apply_apply p).symm
  conv_lhs => rw [hp]
  set Q : (K[X])[X] := bivarEquiv K p
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, bivarEquiv_symm_C,
      bivarEquiv_symm_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_aeval,
      pderiv_X_self, smul_eq_mul, mul_one, Derivation.leibniz_pow,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero, smul_zero, mul_zero, zero_add,
      map_mul, map_pow, bivarEquiv_aeval_X_zero, bivarEquiv_X_one,
      mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp

/-- `pderiv 1` corresponds under `bivarEquiv K` to `Polynomial.derivative` in `(K[X])[X]`. -/
theorem bivarEquiv_pderiv_one {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    bivarEquiv K (pderiv 1 p) = (bivarEquiv K p).derivative := by
  have hp : p = (bivarEquiv K).symm (bivarEquiv K p) := ((bivarEquiv K).symm_apply_apply p).symm
  conv_lhs => rw [hp]
  set Q : (K[X])[X] := bivarEquiv K p
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, bivarEquiv_symm_C,
      bivarEquiv_symm_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_aeval,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, mul_zero, add_zero,
      Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul,
      map_mul, map_mul, map_natCast, map_pow, bivarEquiv_aeval_X_zero, bivarEquiv_X_one,
      Polynomial.derivative_C_mul_X_pow]
    have hcast : (n : (K[X])[X]) = Polynomial.C (n : K[X]) := (Polynomial.C_eq_natCast n).symm
    rw [hcast]
    simp only [Polynomial.C_mul, mul_left_comm, mul_comm]

theorem pderiv_one_eq_zero_iff {K : Type*} [Field K] [CharZero K] (p : MvPolynomial (Fin 2) K) :
    pderiv 1 p = 0 ↔ ∃ q : K[X], p = Polynomial.aeval (R := K) (X (0 : Fin 2)) q := by
  constructor
  · intro hp
    have h0 : (bivarEquiv K p).derivative = 0 := by
      rw [← bivarEquiv_pderiv_one, hp, map_zero]
    obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp h0)
    refine ⟨q, (bivarEquiv K).injective ?_⟩
    rw [bivarEquiv_aeval_X_zero, ← hq]
  · rintro ⟨q, rfl⟩
    rw [Derivation.map_aeval, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero]

theorem pderiv_one_pderiv_one_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) K) :
    pderiv 1 (pderiv 1 p) = 0 ↔
      ∃ q r : K[X], p = Polynomial.aeval (R := K) (X (0 : Fin 2)) q +
        Polynomial.aeval (R := K) (X (0 : Fin 2)) r * X 1 := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (pderiv_one_eq_zero_iff (pderiv 1 p)).mp hp
    have hder : (bivarEquiv K p).derivative = Polynomial.C r := by
      rw [← bivarEquiv_pderiv_one, hr, bivarEquiv_aeval_X_zero]
    have hdeg1 : (bivarEquiv K p).natDegree ≤ 1 := by
      have hd : (bivarEquiv K p).derivative.natDegree = 0 := by rw [hder, Polynomial.natDegree_C]
      have hsub : (bivarEquiv K p).natDegree - 1 ≤ 0 := by
        rw [← Polynomial.natDegree_derivative]
        exact hd.le
      omega
    refine ⟨(bivarEquiv K p).coeff 0, (bivarEquiv K p).coeff 1, (bivarEquiv K).injective ?_⟩
    rw [map_add, map_mul, bivarEquiv_aeval_X_zero, bivarEquiv_aeval_X_zero, bivarEquiv_X_one]
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by omega : (bivarEquiv K p).natDegree < n + 2)]
  · rintro ⟨q, r, rfl⟩
    rw [map_add, Derivation.map_aeval, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero,
      zero_add, Derivation.leibniz, Derivation.map_aeval,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, pderiv_X_self, smul_eq_mul,
      smul_eq_mul, mul_one, mul_zero, add_zero, Derivation.map_aeval,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero]

/-- Coefficient formula for `a * X * Q'` in `(K[X])[X]`. -/
theorem coeff_bivar_C_X_deriv {K : Type*} [Field K] (a : K) (Q : (K[X])[X]) (k : ℕ) :
    (Polynomial.C (Polynomial.C a) * Polynomial.X * Q.derivative).coeff k =
      Polynomial.C (a * (k : K)) * Q.coeff k := by
  rw [mul_assoc, Polynomial.coeff_C_mul]
  rcases k with _ | k
  · simp
  · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
    rw [← Polynomial.C_eq_natCast, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1]
    ring

/-- Coefficient formula for `(a X_0 ∂_0)(p)` under `bivarEquiv`. -/
theorem coeff_bivar_C_X_zero_pderiv_zero {K : Type*} [Field K] (a : K)
    (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    (bivarEquiv K ((C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) p)).coeff k =
      Polynomial.C a * Polynomial.X * ((bivarEquiv K p).coeff k).derivative := by
  rw [smul_eq_mul, map_mul, bivarEquiv_C_mul, bivarEquiv_X_zero, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul, coeff_bivarEquiv_pderiv_zero]

/-- Coefficient formula for `(b X_1 ∂_1)(p)` under `bivarEquiv`. -/
theorem coeff_bivar_C_X_one_pderiv_one {K : Type*} [Field K] (b : K)
    (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    (bivarEquiv K ((C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2) p)).coeff k =
      Polynomial.C ((k : K) * b) * (bivarEquiv K p).coeff k := by
  rw [smul_eq_mul, map_mul, bivarEquiv_C_mul, bivarEquiv_X_one, bivarEquiv_pderiv_one,
    coeff_bivar_C_X_deriv, mul_comm (k : K) b]

/-- Membership in `D.isotropySubgroup` reduces to commutation on generators `X 0` and `X 1`. -/
theorem mem_isotropy_iff_generators {K : Type*} [CommRing K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (ρ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    ρ ∈ D.isotropySubgroup ↔ ρ (D (X 0)) = D (ρ (X 0)) ∧ ρ (D (X 1)) = D (ρ (X 1)) := by
  rw [Derivation.mem_isotropySubgroup_iff_commute]
  refine ⟨fun h ↦ ⟨h (X 0), h (X 1)⟩, ?_⟩
  rintro ⟨h0, h1⟩ p
  have hconj : (D.conjAlgEquiv ρ⁻¹) = D := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    rw [Derivation.conjAlgEquiv_apply]
    change ρ⁻¹ (D (ρ (X i))) = D (X i)
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · apply ρ.injective; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h0]
    · apply ρ.injective; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h1]
  have hinv := DFunLike.congr_fun hconj p
  rw [Derivation.conjAlgEquiv_apply] at hinv
  change ρ⁻¹ (D (ρ p)) = D p at hinv
  have hres := congrArg ρ hinv
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at hres
  exact hres.symm

/-- Polynomial ODE `X q' = q` implies `q = c X`. -/
theorem eq_C_mul_X_of_X_mul_derivative_eq {K : Type*} [Field K] [CharZero K] {q : K[X]}
    (hq : Polynomial.X * q.derivative = q) :
    ∃ c : K, q = Polynomial.C c * Polynomial.X := by
  refine ⟨q.coeff 1, ?_⟩
  ext k
  have hk := congrArg (fun r : K[X] ↦ r.coeff k) hq
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero] at hk
    simp only [Polynomial.coeff_C_mul_X, zero_ne_one, ↓reduceIte]
    exact hk.symm
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hk
    rcases eq_or_ne (k + 1) 1 with h1 | hk1
    · rw [h1]; simp
    · simp only [Polynomial.coeff_C_mul_X, hk1, ↓reduceIte]
      have hne : ((k + 1 : ℕ) : K) - 1 ≠ 0 := fun h ↦ by
        have hk0 : (k : K) = 0 := by push_cast at h; linear_combination h
        have : k = 0 := by exact_mod_cast hk0
        exact hk1 (by omega)
      have hmul : (((k + 1 : ℕ) : K) - 1) * q.coeff (k + 1) = 0 := by
        push_cast at hk ⊢; linear_combination hk
      exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Polynomial ODE `X q' = (1 - i) q` for `i ≥ 2` forces `q = 0`. -/
theorem eq_zero_of_X_mul_derivative_eq_one_sub {K : Type*} [Field K] [CharZero K] {i : ℕ}
    (hi : 2 ≤ i) {q : K[X]} (hq : Polynomial.X * q.derivative = Polynomial.C (1 - (i : K)) * q) :
    q = 0 := by
  ext k
  have hk := congrArg (fun r : K[X] ↦ r.coeff k) hq
  rw [Polynomial.coeff_C_mul] at hk
  rw [Polynomial.coeff_zero]
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero] at hk
    have hne : (1 - (i : K)) ≠ 0 := fun h ↦ by
      have : (1 : K) = (i : K) := sub_eq_zero.mp h
      have h1i : 1 = i := by exact_mod_cast this
      omega
    exact (mul_eq_zero.mp (by linear_combination -hk : (1 - (i : K)) * q.coeff 0 = 0)).resolve_left
      hne
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hk
    have hne : ((k + i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((k + i : ℕ) : K) * q.coeff (k + 1) = 0 := by
      push_cast at hk ⊢; linear_combination hk
    exact (mul_eq_zero.mp hmul).resolve_left hne

end BivariateEquiv

section LinearJordan

open MvPolynomial

variable {K : Type*} [Field K]

private lemma algEquiv_C (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (r : K) :
    σ (C r) = C r := by
  rw [← algebraMap_eq, σ.commutes, algebraMap_eq]

/-- Linear derivation `(a X_0 + b X_1) ∂_0 + (c X_0 + d X_1) ∂_1` on `K[X_0, X_1]`. -/
noncomputable def linearDeriv (a b c d : K) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
    (C c * X (0 : Fin 2) + C d * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)

theorem linearDeriv_def (a b c d : K) :
    linearDeriv a b c d =
      (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
        (C c * X (0 : Fin 2) + C d * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2) := by
  rw [linearDeriv]

theorem linearDeriv_apply (a b c d : K) (p : MvPolynomial (Fin 2) K) :
    linearDeriv a b c d p =
      (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)) * MvPolynomial.pderiv (0 : Fin 2) p +
        (C c * X (0 : Fin 2) + C d * X (1 : Fin 2)) * MvPolynomial.pderiv (1 : Fin 2) p := by
  simp [linearDeriv]

@[simp]
theorem linearDeriv_X_zero (a b c d : K) :
    linearDeriv a b c d (X 0) = C a * X 0 + C b * X 1 := by
  simp [linearDeriv, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

@[simp]
theorem linearDeriv_X_one (a b c d : K) :
    linearDeriv a b c d (X 1) = C c * X 0 + C d * X 1 := by
  simp [linearDeriv, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- Linear automorphism `(a X_0 + b X_1, c X_0 + d X_1)` of `K[X_0, X_1]` when `a d - b c ≠ 0`. -/
noncomputable def linearAut (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.PlaneAutomorphism.mkAffineAut a b 0 c d 0 hdet

@[simp]
theorem linearAut_X_zero (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    linearAut a b c d hdet (X 0) = C a * X 0 + C b * X 1 := by
  simp [linearAut]

@[simp]
theorem linearAut_X_one (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    linearAut a b c d hdet (X 1) = C c * X 0 + C d * X 1 := by
  simp [linearAut]

/-- Every linear derivation `(a X_0 + b X_1) ∂_0 + (c X_0 + d X_1) ∂_1` over an algebraically
closed field is linearly conjugate to one of the canonical Jordan forms (`Remark \ref{obslinear}`):
1. `lam₁ X_0 ∂_0 + lam₂ X_1 ∂_1` (diagonal), or
2. `(lam X_0 + X_1) ∂_0 + lam X_1 ∂_1` (upper Jordan block). -/
theorem linearDeriv_exists_conj_jordan [IsAlgClosed K] (a b c d : K) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      (∃ lam₁ lam₂ : K, (linearDeriv a b c d).conjAlgEquiv φ = linearDeriv lam₁ 0 0 lam₂) ∨
      (∃ lam : K, (linearDeriv a b c d).conjAlgEquiv φ = linearDeriv lam 1 0 lam) := by
  have htri : ∃ (φ₁ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (lam₁ lam₂ u : K),
      (linearDeriv a b c d).conjAlgEquiv φ₁ = linearDeriv lam₁ u 0 lam₂ := by
    by_cases hc0 : c = 0
    · refine ⟨AlgEquiv.refl, a, d, b, ?_⟩
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;> simp [hc0]
    · let P : K[X] := Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X +
        Polynomial.C (a * d - b * c)
      have hP_deg : P.natDegree = 2 := by
        have hdeg_lin : (Polynomial.C (a + d) * Polynomial.X -
            Polynomial.C (a * d - b * c) : K[X]).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))
              (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
        have hP_eq : P = Polynomial.X ^ 2 - (Polynomial.C (a + d) * Polynomial.X -
            Polynomial.C (a * d - b * c)) := by simp only [P]; ring
        rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
          Polynomial.natDegree_X_pow (R := K) 2]
        rw [Polynomial.natDegree_X_pow (R := K) 2]
        exact lt_of_le_of_lt hdeg_lin Nat.one_lt_two
      obtain ⟨lam₁, hlam₁⟩ := IsAlgClosed.exists_root P
        (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (hP_deg.symm ▸ by decide)))
      have hlam₁_eq : lam₁ ^ 2 - (a + d) * lam₁ + (a * d - b * c) = 0 := by
        simpa [P, Polynomial.IsRoot.def] using hlam₁
      have hdet : (0 : K) * (lam₁ - a) - 1 * c ≠ 0 := by simp [hc0]
      let τ := MvPolynomial.PlaneAutomorphism.mkAffineAut (0 : K) 1 0 c (lam₁ - a) 0 hdet
      refine ⟨τ.symm, a + d - lam₁, lam₁, 1, ?_⟩
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have hτ0 : τ (X (0 : Fin 2)) = X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_zero]; simp
        have hτ1 : τ (X (1 : Fin 2)) = C c * X 0 + C (lam₁ - a) * X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_one]; simp
        have hDτ0 : linearDeriv a b c d (τ (X 0)) =
            C (a + d - lam₁) * τ (X 0) + τ (X 1) := by
          rw [hτ0, hτ1, linearDeriv_X_one]
          simp only [map_sub, map_add]
          ring
        have hres : τ.symm (linearDeriv a b c d (τ (X 0))) = C (a + d - lam₁) * X 0 + X 1 := by
          apply τ.injective
          rw [τ.apply_symm_apply, map_add, map_mul, algEquiv_C, hDτ0]
        simpa [linearDeriv] using hres
      · have hτ1 : τ (X (1 : Fin 2)) = C c * X 0 + C (lam₁ - a) * X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_one]; simp
        have heq1 : a * c + (lam₁ - a) * c = lam₁ * c := by ring
        have heq2 : b * c + (lam₁ - a) * d = lam₁ * (lam₁ - a) := by
          linear_combination -hlam₁_eq
        have hDτ1 : linearDeriv a b c d (τ (X 1)) = C lam₁ * τ (X 1) := by
          rw [hτ1, map_add, Derivation.leibniz, Derivation.leibniz,
            ← algebraMap_eq, (linearDeriv a b c d).map_algebraMap,
            (linearDeriv a b c d).map_algebraMap, algebraMap_eq]
          simp only [smul_eq_mul, mul_zero, add_zero, linearDeriv_X_zero, linearDeriv_X_one]
          calc C c * (C a * X (0 : Fin 2) + C b * X 1) +
                C (lam₁ - a) * (C c * X 0 + C d * X 1) =
              C (a * c + (lam₁ - a) * c) * X 0 + C (b * c + (lam₁ - a) * d) * X 1 := by
                simp only [C_add, C_mul]; ring
            _ = C (lam₁ * c) * X 0 + C (lam₁ * (lam₁ - a)) * X 1 := by rw [heq1, heq2]
            _ = C lam₁ * (C c * X 0 + C (lam₁ - a) * X 1) := by simp only [C_mul]; ring
        have hres : τ.symm (linearDeriv a b c d (τ (X 1))) = C lam₁ * X 1 := by
          apply τ.injective
          rw [τ.apply_symm_apply, map_mul, algEquiv_C, hDτ1]
        simpa [linearDeriv] using hres
  obtain ⟨φ₁, lam₁, lam₂, u, htri'⟩ := htri
  by_cases hu0 : u = 0
  · refine ⟨φ₁, Or.inl ⟨lam₁, lam₂, ?_⟩⟩
    rwa [hu0] at htri'
  · by_cases hlam : lam₁ = lam₂
    · subst hlam
      let s := MvPolynomial.diagAut (1 : Kˣ) (Units.mk0 u⁻¹ (inv_ne_zero hu0))
      refine ⟨φ₁.trans s, Or.inr ⟨lam₁, ?_⟩⟩
      rw [Derivation.conjAlgEquiv_trans, htri']
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      rw [Derivation.conjAlgEquiv_apply]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [diagAut_symm, inv_one, diagAut_X_zero, Units.val_one, C_1, one_mul,
          linearDeriv_X_zero, map_add, map_mul, map_mul, algEquiv_C, algEquiv_C,
          diagAut_X_zero, diagAut_X_one, Units.val_one, Units.val_mk0, C_1, one_mul,
          ← mul_assoc, ← C_mul, mul_inv_cancel₀ hu0, C_1, one_mul, linearDeriv_X_zero, C_1, one_mul]
      · rw [diagAut_symm, diagAut_X_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
          Derivation.leibniz, ← algebraMap_eq, (linearDeriv lam₁ u 0 lam₁).map_algebraMap,
          algebraMap_eq, smul_zero, add_zero, smul_eq_mul, linearDeriv_X_one, map_mul, algEquiv_C,
          map_add, map_mul, map_mul, algEquiv_C, algEquiv_C, diagAut_X_one, Units.val_mk0,
          C_0, zero_mul, zero_add]
        have hinv : (C u * C lam₁ * C u⁻¹ : MvPolynomial (Fin 2) K) = C lam₁ := by
          rw [mul_assoc, mul_comm (C lam₁), ← mul_assoc, ← C_mul, mul_inv_cancel₀ hu0, C_1, one_mul]
        rw [← mul_assoc, ← mul_assoc, hinv, linearDeriv_X_one, C_0, zero_mul, zero_add]
    · let t := u / (lam₁ - lam₂)
      have hsub : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hlam
      let τ := MvPolynomial.PlaneAutomorphism.mkAffineAut (1 : K) t 0 0 1 0 (by simp)
      refine ⟨φ₁.trans τ.symm, Or.inl ⟨lam₁, lam₂, ?_⟩⟩
      rw [Derivation.conjAlgEquiv_trans, htri']
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have hτ0 : τ (X (0 : Fin 2)) = X 0 + C t * X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_zero]; simp
        have hDτ0 : linearDeriv lam₁ u 0 lam₂ (τ (X 0)) = C lam₁ * τ (X 0) := by
          rw [hτ0, map_add, Derivation.leibniz, ← algebraMap_eq,
            (linearDeriv lam₁ u 0 lam₂).map_algebraMap, algebraMap_eq, linearDeriv_X_zero,
            linearDeriv_X_one]
          simp only [smul_eq_mul, mul_zero, C_0, add_zero]
          have ht : u + t * lam₂ = lam₁ * t := by
            dsimp only [t]; field_simp [hsub]; ring
          calc C lam₁ * X (0 : Fin 2) + C u * X 1 + C t * (0 * X 0 + C lam₂ * X 1) =
              C lam₁ * X 0 + C (u + t * lam₂) * X 1 := by simp only [C_add, C_mul]; ring
            _ = C lam₁ * X 0 + C (lam₁ * t) * X 1 := by rw [ht]
            _ = C lam₁ * (X 0 + C t * X 1) := by simp only [C_mul]; ring
        have hres : τ.symm (linearDeriv lam₁ u 0 lam₂ (τ (X 0))) = C lam₁ * X 0 := by
          apply τ.injective
          rw [τ.apply_symm_apply, map_mul, algEquiv_C, hDτ0]
        simpa [linearDeriv] using hres
      · have hτ1 : τ (X (1 : Fin 2)) = X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_one]; simp
        have hDτ1 : linearDeriv lam₁ u 0 lam₂ (τ (X 1)) = C lam₂ * τ (X 1) := by
          rw [hτ1, linearDeriv_X_one]; simp
        have hres : τ.symm (linearDeriv lam₁ u 0 lam₂ (τ (X 1))) = C lam₂ * X 1 := by
          apply τ.injective
          rw [τ.apply_symm_apply, map_mul, algEquiv_C, hDτ1]
        simpa [linearDeriv] using hres

/-- Every invertible linear automorphism `(a X_0 + b X_1, c X_0 + d X_1)` over an algebraically
closed field is linearly conjugate to one of the three canonical Jordan forms
(`Remark \ref{rem:Jordan}`):
1. `(μ₁ X_0, μ₂ X_1)` with `μ₁ ≠ μ₂`,
2. `(μ X_0, μ X_1)`, or
3. `(μ (X_0 + X_1), μ X_1)`. -/
theorem linearAut_exists_conj_jordan [IsAlgClosed K] (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      (∃ μ₁ μ₂ : Kˣ, μ₁ ≠ μ₂ ∧
        φ * linearAut a b c d hdet * φ⁻¹ = MvPolynomial.diagAut μ₁ μ₂) ∨
      (∃ μ : Kˣ,
        φ * linearAut a b c d hdet * φ⁻¹ = MvPolynomial.diagAut μ μ) ∨
      (∃ μ : Kˣ,
        (φ * linearAut a b c d hdet * φ⁻¹) (X 0) = C (μ : K) * (X 0 + X 1) ∧
          (φ * linearAut a b c d hdet * φ⁻¹) (X 1) = C (μ : K) * X 1) := by
  have htri : ∃ (φ₁ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (μ₁ μ₂ : Kˣ) (u : K),
      (φ₁ * linearAut a b c d hdet * φ₁⁻¹) (X 0) = C (μ₁ : K) * X 0 + C u * X 1 ∧
        (φ₁ * linearAut a b c d hdet * φ₁⁻¹) (X 1) = C (μ₂ : K) * X 1 := by
    by_cases hc0 : c = 0
    · have had : a * d ≠ 0 := by simpa [hc0] using hdet
      have ha0 : a ≠ 0 := left_ne_zero_of_mul had
      have hd0 : d ≠ 0 := right_ne_zero_of_mul had
      refine ⟨1, Units.mk0 a ha0, Units.mk0 d hd0, b, ?_, ?_⟩
      · simp [hc0]
      · simp [hc0]
    · let P : K[X] := Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X +
        Polynomial.C (a * d - b * c)
      have hP_deg : P.natDegree = 2 := by
        have hdeg_lin : (Polynomial.C (a + d) * Polynomial.X -
            Polynomial.C (a * d - b * c) : K[X]).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))
              (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
        have hP_eq : P = Polynomial.X ^ 2 - (Polynomial.C (a + d) * Polynomial.X -
            Polynomial.C (a * d - b * c)) := by simp only [P]; ring
        rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
          Polynomial.natDegree_X_pow (R := K) 2]
        rw [Polynomial.natDegree_X_pow (R := K) 2]
        exact lt_of_le_of_lt hdeg_lin Nat.one_lt_two
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root P
        (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (hP_deg.symm ▸ by decide)))
      have hlam_eq : lam ^ 2 - (a + d) * lam + (a * d - b * c) = 0 := by
        simpa [P, Polynomial.IsRoot.def] using hlam
      have hlam_ne : lam ≠ 0 := fun h0 ↦ by
        rw [h0] at hlam_eq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_self, zero_add] at hlam_eq
        exact hdet hlam_eq
      have hother_ne : a + d - lam ≠ 0 := fun h0 ↦ by
        have heq : lam = a + d := (sub_eq_zero.mp h0).symm
        rw [heq] at hlam_eq
        have : a * d - b * c = 0 := by linear_combination hlam_eq
        exact hdet this
      have hdet_τ : (0 : K) * (lam - a) - 1 * c ≠ 0 := by simp [hc0]
      let τ := MvPolynomial.PlaneAutomorphism.mkAffineAut (0 : K) 1 0 c (lam - a) 0 hdet_τ
      refine ⟨τ.symm, Units.mk0 (a + d - lam) hother_ne, Units.mk0 lam hlam_ne, 1, ?_, ?_⟩
      · change τ.symm (linearAut a b c d hdet (τ (X 0))) = _
        have hτ0 : τ (X (0 : Fin 2)) = X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_zero]; simp
        have hτ1 : τ (X (1 : Fin 2)) = C c * X 0 + C (lam - a) * X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_one]; simp
        apply τ.injective
        rw [τ.apply_symm_apply, map_add, map_mul, algEquiv_C, hτ0, linearAut_X_one, C_1, one_mul,
          hτ1]
        simp only [Units.val_mk0, map_sub, map_add]
        ring
      · change τ.symm (linearAut a b c d hdet (τ (X 1))) = _
        have hτ1 : τ (X (1 : Fin 2)) = C c * X 0 + C (lam - a) * X 1 := by
          rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_one]; simp
        have heq1 : a * c + (lam - a) * c = lam * c := by ring
        have heq2 : b * c + (lam - a) * d = lam * (lam - a) := by
          linear_combination -hlam_eq
        apply τ.injective
        rw [τ.apply_symm_apply, map_mul, algEquiv_C, hτ1, map_add, map_mul, map_mul, algEquiv_C,
          algEquiv_C, linearAut_X_zero, linearAut_X_one]
        calc C c * (C a * X (0 : Fin 2) + C b * X 1) +
              C (lam - a) * (C c * X 0 + C d * X 1) =
            C (a * c + (lam - a) * c) * X 0 + C (b * c + (lam - a) * d) * X 1 := by
              simp only [C_add, C_mul]; ring
          _ = C (lam * c) * X 0 + C (lam * (lam - a)) * X 1 := by rw [heq1, heq2]
          _ = C lam * (C c * X 0 + C (lam - a) * X 1) := by simp only [C_mul]; ring
  obtain ⟨φ₁, μ₁, μ₂, u, h0, h1⟩ := htri
  let ψ₁ := φ₁ * linearAut a b c d hdet * φ₁⁻¹
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    by_cases hu0 : u = 0
    · refine ⟨φ₁, Or.inr (Or.inl ⟨μ₁, ?_⟩)⟩
      apply AlgEquiv.ext
      intro p
      change ψ₁.toAlgHom p = (MvPolynomial.diagAut μ₁ μ₁).toAlgHom p
      refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) p
      fin_cases i
      · change ψ₁ (X 0) = MvPolynomial.diagAut μ₁ μ₁ (X 0)
        rw [h0, hu0, C_0, zero_mul, add_zero, diagAut_X_zero]
      · change ψ₁ (X 1) = MvPolynomial.diagAut μ₁ μ₁ (X 1)
        rw [h1, diagAut_X_one]
    · have hc : (μ₁ : K) / u ≠ 0 := div_ne_zero μ₁.ne_zero hu0
      let s := MvPolynomial.diagAut (1 : Kˣ) (Units.mk0 ((μ₁ : K) / u) hc)
      refine ⟨s * φ₁, Or.inr (Or.inr ⟨μ₁, ?_, ?_⟩)⟩
      · have heq : (s * φ₁) * linearAut a b c d hdet * (s * φ₁)⁻¹ = s * ψ₁ * s⁻¹ := by
          simp only [ψ₁]; group
        rw [heq]
        change s (ψ₁ (s.symm (X 0))) = _
        rw [diagAut_symm, inv_one, diagAut_X_zero, Units.val_one, C_1, one_mul, h0, map_add,
          map_mul, map_mul, algEquiv_C, algEquiv_C, diagAut_X_zero, diagAut_X_one,
          Units.val_one, Units.val_mk0, C_1, one_mul]
        have hmu : (C u * C ((μ₁ : K) / u) : MvPolynomial (Fin 2) K) = C (μ₁ : K) := by
          rw [← C_mul, mul_div_cancel₀ _ hu0]
        rw [← mul_assoc, hmu]
        ring
      · have heq : (s * φ₁) * linearAut a b c d hdet * (s * φ₁)⁻¹ = s * ψ₁ * s⁻¹ := by
          simp only [ψ₁]; group
        rw [heq]
        change s (ψ₁ (s.symm (X 1))) = _
        rw [diagAut_symm, diagAut_X_one, map_mul, algEquiv_C, h1, map_mul s, map_mul s,
          algEquiv_C, algEquiv_C,
          show s (X (1 : Fin 2)) = C ((Units.mk0 ((μ₁ : K) / u) hc : Kˣ) : K) * X 1 from
            diagAut_X_one _ _,
          Units.val_inv_eq_inv_val, Units.val_mk0]
        have hinv : (MvPolynomial.C (((μ₁ : K) / u)⁻¹) * MvPolynomial.C (μ₁ : K) *
            MvPolynomial.C ((μ₁ : K) / u) : MvPolynomial (Fin 2) K) = MvPolynomial.C (μ₁ : K) := by
          rw [mul_right_comm, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
        rw [← mul_assoc (MvPolynomial.C (((μ₁ : K) / u)⁻¹)),
          ← mul_assoc (MvPolynomial.C (((μ₁ : K) / u)⁻¹) * _), hinv]
  · let t := u / ((μ₁ : K) - (μ₂ : K))
    have hsub : (μ₁ : K) - (μ₂ : K) ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ hμ (Units.ext heq))
    let τ := MvPolynomial.PlaneAutomorphism.mkAffineAut (1 : K) t 0 0 1 0 (by simp)
    refine ⟨τ.symm * φ₁, Or.inl ⟨μ₁, μ₂, hμ, ?_⟩⟩
    have heq : (τ.symm * φ₁) * linearAut a b c d hdet * (τ.symm * φ₁)⁻¹ = τ.symm * ψ₁ * τ := by
      simp only [ψ₁]
      change τ.symm * φ₁ * linearAut a b c d hdet * (φ₁⁻¹ * τ.symm⁻¹) =
        τ.symm * (φ₁ * linearAut a b c d hdet * φ₁⁻¹) * τ
      rw [show τ.symm⁻¹ = τ from rfl]
      group
    rw [heq]
    apply AlgEquiv.ext
    intro p
    change (τ.symm * ψ₁ * τ).toAlgHom p = (MvPolynomial.diagAut μ₁ μ₂).toAlgHom p
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) p
    fin_cases i
    · change τ.symm (ψ₁ (τ (X 0))) = MvPolynomial.diagAut μ₁ μ₂ (X 0)
      have hτ0 : τ (X (0 : Fin 2)) = X 0 + C t * X 1 := by
        rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_zero]; simp
      have hψτ0 : ψ₁ (τ (X 0)) = C (μ₁ : K) * τ (X 0) := by
        rw [hτ0, map_add, map_mul, algEquiv_C, h0, h1]
        have ht : u + t * (μ₂ : K) = (μ₁ : K) * t := by
          dsimp only [t]; field_simp [hsub]; ring
        calc C (μ₁ : K) * X (0 : Fin 2) + C u * X 1 + C t * (C (μ₂ : K) * X 1) =
            C (μ₁ : K) * X 0 + C (u + t * (μ₂ : K)) * X 1 := by simp only [C_add, C_mul]; ring
          _ = C (μ₁ : K) * X 0 + C ((μ₁ : K) * t) * X 1 := by rw [ht]
          _ = C (μ₁ : K) * (X 0 + C t * X 1) := by simp only [C_mul]; ring
      rw [hψτ0, map_mul, algEquiv_C, τ.symm_apply_apply, diagAut_X_zero]
    · change τ.symm (ψ₁ (τ (X 1))) = MvPolynomial.diagAut μ₁ μ₂ (X 1)
      have hτ1 : τ (X (1 : Fin 2)) = X 1 := by
        rw [MvPolynomial.PlaneAutomorphism.mkAffineAut_X_one]; simp
      have hψτ1 : ψ₁ (τ (X 1)) = C (μ₂ : K) * τ (X 1) := by rw [hτ1, h1]
      rw [hψτ1, map_mul, algEquiv_C, τ.symm_apply_apply, diagAut_X_one]

end LinearJordan

end Papers.arxiv_2603_23709
