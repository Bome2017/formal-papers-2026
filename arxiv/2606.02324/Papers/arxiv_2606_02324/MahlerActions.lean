module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2606_02324.MahlerAlgebra

import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Mahler Actions on Polynomials and Rational Functions, Necklace Operators, and Annihilators

This module defines the polynomial and rational-function actions of the Mahler algebras, the
generalized necklace rational functions $M_n(f) = \psi_n f$, and the Mahler annihilator ideal
$\mathrm{Ann}_R(f)$ for `arXiv:2606.02324v1`:

1. **Polynomial and rational actions**: `posMahlerPolyAction` on $\mathbb{Z}[X]$ with faithfulness
   on $X$ (`posMahlerPolyAction_X_eq_zero_iff`), $\mathbb{Q}$-algebra power-substitution
   endomorphisms `substZPow` ($f(X) \mapsto f(X^m)$ for $m \in \mathbb{Z}^\circ$), and the
   additive Mahler action `mahlerAction` of $\mathbb{Z}[\mathbb{Z}^\circ]$ on $\mathbb{Q}(X)$.
2. **Generalized necklace rational functions**: `necklaceRatFunc` ($M_n(f) = \psi_n f$) and its
   linearity, constant-annihilation ($n > 1$), and coprime composition identities.
3. **Symmetry annihilators**: `mahlerAnnihilator` ($\mathrm{Ann}_R(f)$) and the canonical
   inversion-symmetry generators `invSymmetryPlus` ($[1] + [-1]$) and `invSymmetryMinus`
   ($[1] - [-1]$).

## Main declarations

- `Papers.«arxiv-2606.02324».posMahlerPolyAction`,
  `Papers.«arxiv-2606.02324».posMahlerPolyAction_X_eq_zero_iff`
- `Papers.«arxiv-2606.02324».substZPow`, `Papers.«arxiv-2606.02324».mahlerAction`,
  `Papers.«arxiv-2606.02324».necklaceRatFunc`
- `Papers.«arxiv-2606.02324».mahlerAnnihilator`,
  `Papers.«arxiv-2606.02324».invSymmetryPlus`, `Papers.«arxiv-2606.02324».invSymmetryMinus`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Section 2.1 (lines 309–329): `posMahlerPolyAction`, `posMahlerPolyAction_X_eq_zero_iff`,
    `substZPow`, `mahlerAction`, `necklaceRatFunc`.
  - Section 2.2 Definition (`REU2025_arxiv.tex`:552–556): `mahlerAnnihilator`, `invSymmetryPlus`,
    `invSymmetryMinus`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped nonZeroDivisors


/-- Action of $\mathbb{Z}[\mathbb{N}^\circ]$ on $\mathbb{Z}[X]$ sending
$[m] \cdot f(X) = f(X^m)$. -/
noncomputable def posMahlerPolyAction : MonoidAlgebra ℤ ℕ+ →+* Module.End ℤ ℤ[X] :=
  MonoidAlgebra.liftNCRingHom (algebraMap ℤ (Module.End ℤ ℤ[X]))
    ({ toFun (m : ℕ+) :=
        { toFun f := f.comp (X ^ (m : ℕ))
          map_add' _ _ := Polynomial.add_comp
          map_smul' _ _ := by simp }
       map_one' := by ext k; simp
       map_mul' a b := by
         ext k d
         simp only [PNat.mul_coe, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
           Function.comp_apply, monomial_comp, eq_intCast, Int.cast_one, one_mul,
           FunLike.coe_mul_eq_comp, pow_comp, X_comp]
         rw [← pow_mul, mul_assoc, pow_mul, pow_mul] } :
      ℕ+ →* Module.End ℤ ℤ[X])
    fun x _ ↦ Algebra.commute_algebraMap_left x _

theorem posMahlerPolyAction_def :
    posMahlerPolyAction = MonoidAlgebra.liftNCRingHom (algebraMap ℤ (Module.End ℤ ℤ[X]))
      ({ toFun (m : ℕ+) :=
          { toFun f := f.comp (X ^ (m : ℕ))
            map_add' _ _ := Polynomial.add_comp
            map_smul' _ _ := by simp }
         map_one' := by ext k; simp
         map_mul' a b := by
           ext k d
           simp only [PNat.mul_coe, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
             Function.comp_apply, monomial_comp, eq_intCast, Int.cast_one, one_mul,
             FunLike.coe_mul_eq_comp, pow_comp, X_comp]
           rw [← pow_mul, mul_assoc, pow_mul, pow_mul] } :
        ℕ+ →* Module.End ℤ ℤ[X])
      (fun x _ ↦ Algebra.commute_algebraMap_left x _) := by rfl

@[simp, grind =]
theorem posMahlerPolyAction_single (m : ℕ+) (c : ℤ) (f : ℤ[X]) :
    posMahlerPolyAction (MonoidAlgebra.single m c) f = c • f.comp (X ^ (m : ℕ)) := by
  rw [posMahlerPolyAction_def, MonoidAlgebra.liftNCRingHom_single]
  rfl

private lemma end_finset_sum_apply {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Finset ι) (L : ι → Module.End R M) (x : M) :
    (∑ i ∈ s, L i) x = ∑ i ∈ s, L i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

/-- Faithfulness on $X$: for $\alpha \in \mathbb{Z}[\mathbb{N}^\circ]$, $\alpha X = 0$ in
$\mathbb{Z}[X]$ if and only if $\alpha = 0$. -/
@[simp]
theorem posMahlerPolyAction_X_eq_zero_iff {α : MonoidAlgebra ℤ ℕ+} :
    posMahlerPolyAction α X = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext m
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (m : ℕ)) h
  rw [monoidAlgebra_eq_sum_support α, map_sum, end_finset_sum_apply,
    poly_coeff_sum, Polynomial.coeff_zero] at hcoeff
  simp only [posMahlerPolyAction_single, Polynomial.X_comp, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Polynomial.coeff_X_pow] at hcoeff
  classical
  by_cases hm : m ∈ α.coeff.support
  · rw [Finset.sum_eq_single m] at hcoeff
    · simpa using hcoeff
    · intro b _ hbm
      have hne : (m : ℕ) ≠ (b : ℕ) := fun hv ↦ hbm (PNat.eq hv.symm)
      simp [hne]
    · intro hnot; exact (hnot hm).elim
  · simpa using Finsupp.notMem_support_iff.mp hm

/-- Injectivity of the polynomial evaluation $p(X) \mapsto p(X^m)$ in $\mathbb{Q}(X)$ for every
$m \in \mathbb{Z}^\circ$. -/
theorem aeval_X_zpow_injective (m : ℤ⁰) :
    Function.Injective
      (Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ) := by
  have hm0 : (m : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.2
  rw [injective_iff_map_eq_zero]
  intro p hp
  rcases lt_trichotomy (m : ℤ) 0 with hneg | hzero | hpos
  · obtain ⟨k, hk_pos, hk⟩ : ∃ k : ℕ, 0 < k ∧ (m : ℤ) = -(k : ℤ) :=
      ⟨(-m : ℤ).toNat, by omega, by omega⟩
    rw [hk, zpow_neg, zpow_natCast] at hp
    have hXk0 : (RatFunc.X : RatFunc ℚ) ^ k ≠ 0 := pow_ne_zero k RatFunc.X_ne_zero
    by_contra hp0
    have hmul : ((RatFunc.X : RatFunc ℚ) ^ k) ^ p.natDegree *
        Polynomial.aeval (((RatFunc.X : RatFunc ℚ) ^ k)⁻¹) p = 0 := by rw [hp, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul
    have hpoly : ∑ i ∈ Finset.range (p.natDegree + 1),
        RatFunc.C (p.coeff i) * ((RatFunc.X : RatFunc ℚ) ^ k) ^ (p.natDegree - i) = 0 := by
      rw [← hmul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, inv_pow, ← Nat.sub_add_cancel hle,
        pow_add ((RatFunc.X : RatFunc ℚ) ^ k) (p.natDegree - i) i, Nat.add_sub_cancel]
      have hC : (algebraMap ℚ (RatFunc ℚ)) (p.coeff i) = RatFunc.C (p.coeff i) := by simp
      rw [hC]
      have hinv : ((RatFunc.X : RatFunc ℚ) ^ k) ^ i * (((RatFunc.X : RatFunc ℚ) ^ k) ^ i)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero i hXk0)
      linear_combination RatFunc.C (p.coeff i) * ((RatFunc.X : RatFunc ℚ) ^ k) ^ (p.natDegree - i) *
        hinv.symm
    have hmap : algebraMap ℚ[X] (RatFunc ℚ)
        (∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff i) * (X ^ k) ^ (p.natDegree - i)) = 0 := by
      simpa [map_sum, map_mul, map_pow] using hpoly
    have hzero_poly :=
      (map_eq_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mp hmap
    have hcoeff0 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hzero_poly
    simp only [poly_coeff_sum, Polynomial.coeff_zero, Polynomial.coeff_C_mul,
      ← pow_mul, Polynomial.coeff_X_pow] at hcoeff0
    rw [Finset.sum_eq_single p.natDegree] at hcoeff0
    · simp only [Nat.sub_self, mul_zero, ↓reduceIte, mul_one] at hcoeff0
      exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hcoeff0)
    · intro i hi hne
      have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub_pos : 0 < p.natDegree - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
      have hmul_ne : k * (p.natDegree - i) ≠ 0 := mul_ne_zero hk_pos.ne' hsub_pos.ne'
      simp [hmul_ne.symm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  · exact (hm0 hzero).elim
  · obtain ⟨k, hk_pos, hk⟩ : ∃ k : ℕ, 0 < k ∧ (m : ℤ) = (k : ℤ) :=
      ⟨(m : ℤ).toNat, by omega, by omega⟩
    rw [hk, zpow_natCast] at hp
    have hEq : ∀ q : ℚ[X], Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ k) q =
        algebraMap ℚ[X] (RatFunc ℚ) (q.comp (X ^ k)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
      | monomial n a => simp [Polynomial.monomial_comp, ← pow_mul, mul_comm k n]
    have hmap : algebraMap ℚ[X] (RatFunc ℚ) (p.comp (X ^ k)) = 0 := by rwa [← hEq p]
    have hcomp0 :=
      (map_eq_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mp hmap
    rcases Polynomial.comp_eq_zero_iff.mp hcomp0 with rfl | ⟨_, hXk⟩
    · rfl
    · have hkdeg := congrArg Polynomial.natDegree hXk
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hkdeg
      omega

/-- The $\mathbb{Q}$-algebra endomorphism $f(X) \mapsto f(X^m)$ of $\mathbb{Q}(X)$ for
$m \in \mathbb{Z}^\circ$. -/
noncomputable def substZPow (m : ℤ⁰) : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ :=
  { RatFunc.liftRingHom
      (Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_X_zpow_injective m)) with
    commutes' c := by simp }

theorem substZPow_def (m : ℤ⁰) :
    substZPow m =
      { RatFunc.liftRingHom
          (Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_X_zpow_injective m)) with
        commutes' c := by simp } := by
  rfl

theorem substZPow_apply_div (m : ℤ⁰) (p q : ℚ[X]) :
    substZPow m (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) p /
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) q :=
  RatFunc.liftRingHom_apply_div
    (Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_X_zpow_injective m)) p q

@[simp, grind =]
theorem substZPow_algebraMap (m : ℤ⁰) (p : ℚ[X]) :
    substZPow m (algebraMap ℚ[X] (RatFunc ℚ) p) =
      Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) p := by
  have h := substZPow_apply_div m p 1
  simpa using h

@[simp, grind =]
theorem substZPow_X (m : ℤ⁰) : substZPow m RatFunc.X = RatFunc.X ^ (m : ℤ) := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [substZPow_algebraMap, Polynomial.aeval_X]

@[grind =]
theorem substZPow_C (m : ℤ⁰) (c : ℚ) : substZPow m (RatFunc.C c) = RatFunc.C c := by
  simp

private lemma aeval_ratFunc_X (p : ℚ[X]) :
    (Polynomial.aeval (RatFunc.X : RatFunc ℚ) : ℚ[X] →ₐ[ℚ] RatFunc ℚ) p =
      algebraMap ℚ[X] (RatFunc ℚ) p := by
  induction p using Polynomial.induction_on' with
  | add g h hg hh => simp [hg, hh]
  | monomial k c => simp

@[simp]
theorem substZPow_one : substZPow 1 = AlgHom.id ℚ (RatFunc ℚ) := by
  apply AlgHom.ext; intro f
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [substZPow_apply_div]
  simp only [OneMemClass.coe_one, zpow_one]
  rw [aeval_ratFunc_X, aeval_ratFunc_X, RatFunc.num_div_denom]
  rfl

theorem substZPow_comp (m n : ℤ⁰) :
    (substZPow m).comp (substZPow n) = substZPow (m * n) := by
  apply AlgHom.ext; intro f
  conv_lhs => rw [← RatFunc.num_div_denom f]
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [AlgHom.comp_apply, substZPow_apply_div, substZPow_apply_div, map_div₀]
  have hpoly : ∀ r : ℚ[X],
      substZPow m (Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) r) =
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ ((m * n : ℤ⁰) : ℤ)) r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add g h hg hh => simp [hg, hh]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_zpow₀,
        substZPow_X, Submonoid.coe_mul, ← zpow_mul, mul_comm (m : ℤ) (n : ℤ)]
      rw [AlgHom.commutes]
  rw [hpoly f.num, hpoly f.denom]

@[simp]
theorem substZPow_substZPow (m n : ℤ⁰) (f : RatFunc ℚ) :
    substZPow m (substZPow n f) = substZPow (m * n) f :=
  AlgHom.congr_fun (substZPow_comp m n) f

/-- Action of the Mahler algebra $R = \mathbb{Z}[\mathbb{Z}^\circ]$ on $M = \mathbb{Q}(X)$ sending
$\alpha = \sum_m a_m [m]$ to $f(X) \mapsto \sum_m a_m f(X^m)$. -/
noncomputable def mahlerAction : MonoidAlgebra ℤ ℤ⁰ →+* Module.End ℚ (RatFunc ℚ) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (Module.End ℚ (RatFunc ℚ)))
    { toFun m := (substZPow m).toLinearMap
      map_one' := by ext f; simp
      map_mul' m n := by ext f; simp [mul_apply_eq_comp] }
    fun x y ↦ by ext f; simp [mul_apply_eq_comp]

theorem mahlerAction_def :
    mahlerAction = MonoidAlgebra.liftNCRingHom (Int.castRingHom (Module.End ℚ (RatFunc ℚ)))
      { toFun m := (substZPow m).toLinearMap
        map_one' := by ext f; simp
        map_mul' m n := by ext f; simp [mul_apply_eq_comp] }
      (fun x y ↦ by ext f; simp [mul_apply_eq_comp]) := by rfl

@[simp, grind =]
theorem mahlerAction_single (m : ℤ⁰) (c : ℤ) (f : RatFunc ℚ) :
    mahlerAction (MonoidAlgebra.single m c) f = c • substZPow m f := by
  rw [mahlerAction_def, MonoidAlgebra.liftNCRingHom_single]
  simp [mul_apply_eq_comp]

theorem mahlerAction_eq_sum_support (α : MonoidAlgebra ℤ ℤ⁰) (f : RatFunc ℚ) :
    mahlerAction α f = ∑ m ∈ α.coeff.support, α.coeff m • substZPow m f := by
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, end_finset_sum_apply]
  simp

theorem mahlerAction_ratCast (α : MonoidAlgebra ℤ ℤ⁰) (c : ℚ) :
    mahlerAction α (c : RatFunc ℚ) = (∑ m ∈ α.coeff.support, α.coeff m) • (c : RatFunc ℚ) := by
  rw [mahlerAction_eq_sum_support, Finset.sum_smul]
  simp

theorem mahlerAction_C (α : MonoidAlgebra ℤ ℤ⁰) (c : ℚ) :
    mahlerAction α (RatFunc.C c) = (∑ m ∈ α.coeff.support, α.coeff m) • RatFunc.C c := by
  simpa using mahlerAction_ratCast α c

theorem mahlerAction_posToMahler_ratCast (α : MonoidAlgebra ℤ ℕ+) (c : ℚ) :
    mahlerAction (posToMahler α) (c : RatFunc ℚ) = posAugmentation α • (c : RatFunc ℚ) := by
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  conv_rhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, map_sum, end_finset_sum_apply, map_sum, Finset.sum_smul]
  simp

theorem mahlerAction_posToMahler_C (α : MonoidAlgebra ℤ ℕ+) (c : ℚ) :
    mahlerAction (posToMahler α) (RatFunc.C c) = posAugmentation α • RatFunc.C c := by
  simpa using mahlerAction_posToMahler_ratCast α c

/-- Compatibility between `posMahlerPolyAction` on $\mathbb{Z}[X]$ and `mahlerAction` on
$\mathbb{Q}(X)$. -/
theorem mahlerAction_posToMahler_intCast_poly (α : MonoidAlgebra ℤ ℕ+) (p : ℤ[X]) :
    mahlerAction (posToMahler α)
      (algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ))) =
      algebraMap ℚ[X] (RatFunc ℚ) ((posMahlerPolyAction α p).map (Int.castRingHom ℚ)) := by
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  conv_rhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, map_sum, end_finset_sum_apply, map_sum, end_finset_sum_apply,
    Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmap_zsmul : ((α.coeff m • p.comp (X ^ (m : ℕ))).map (Int.castRingHom ℚ)) =
      α.coeff m • (p.comp (X ^ (m : ℕ))).map (Int.castRingHom ℚ) :=
    map_zsmul (Polynomial.mapRingHom (Int.castRingHom ℚ)) (α.coeff m) (p.comp (X ^ (m : ℕ)))
  rw [posToMahler_single, mahlerAction_single, posMahlerPolyAction_single, hmap_zsmul, map_zsmul]
  congr 1
  rw [substZPow_algebraMap, coe_pnatToNonZeroInt, zpow_natCast]
  induction p using Polynomial.induction_on' with
  | add g h hg hh => simp [hg, hh, Polynomial.add_comp, Polynomial.map_add]
  | monomial k a =>
    simp [Polynomial.monomial_comp, Polynomial.map_monomial, ← pow_mul, mul_comm (m : ℕ) k]

/-- The $n$-th generalized necklace rational function $M_n(f) = \psi_n f \in \mathbb{Q}(X)$. -/
noncomputable def necklaceRatFunc (n : ℕ) (f : RatFunc ℚ) : RatFunc ℚ :=
  mahlerAction (mahlerPsi n) f

theorem necklaceRatFunc_def (n : ℕ) (f : RatFunc ℚ) :
    necklaceRatFunc n f = mahlerAction (mahlerPsi n) f := by rfl

@[simp]
theorem necklaceRatFunc_zero_left (f : RatFunc ℚ) : necklaceRatFunc 0 f = 0 := by
  simp [necklaceRatFunc]

@[simp]
theorem necklaceRatFunc_one_left (f : RatFunc ℚ) : necklaceRatFunc 1 f = f := by
  simp [necklaceRatFunc]

@[simp]
theorem necklaceRatFunc_zero_right (n : ℕ) : necklaceRatFunc n 0 = 0 := by
  simp [necklaceRatFunc]

theorem necklaceRatFunc_add (n : ℕ) (f g : RatFunc ℚ) :
    necklaceRatFunc n (f + g) = necklaceRatFunc n f + necklaceRatFunc n g :=
  map_add (mahlerAction (mahlerPsi n)) f g

theorem necklaceRatFunc_sub (n : ℕ) (f g : RatFunc ℚ) :
    necklaceRatFunc n (f - g) = necklaceRatFunc n f - necklaceRatFunc n g :=
  map_sub (mahlerAction (mahlerPsi n)) f g

theorem necklaceRatFunc_C_of_one_lt {n : ℕ} (hn : 1 < n) (c : ℚ) :
    necklaceRatFunc n (RatFunc.C c) = 0 := by
  rw [necklaceRatFunc_def, mahlerPsi_def, mahlerAction_posToMahler_C,
    posAugmentation_posPsi_of_one_lt hn, zero_smul]

theorem necklaceRatFunc_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (f : RatFunc ℚ) :
    necklaceRatFunc (m * n) f = necklaceRatFunc m (necklaceRatFunc n f) := by
  rw [necklaceRatFunc_def, mahlerPsi_mul_of_coprime hcop, map_mul, mul_apply_eq_comp,
    ← necklaceRatFunc_def, ← necklaceRatFunc_def]



/-- The annihilator ideal $\mathrm{Ann}_R(f) = \{r \in \mathbb{Z}[\mathbb{Z}^\circ] \mid r f = 0\}$
encoding Mahler symmetries of $f \in \mathbb{Q}(X)$. -/
noncomputable def mahlerAnnihilator (f : RatFunc ℚ) : Ideal (MonoidAlgebra ℤ ℤ⁰) where
  carrier := {r : MonoidAlgebra ℤ ℤ⁰ | mahlerAction r f = 0}
  add_mem' {a b} ha hb := by
    change mahlerAction (a + b) f = 0
    rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  zero_mem' := by change mahlerAction 0 f = 0; simp
  smul_mem' c {a} ha := by
    change mahlerAction (c * a) f = 0
    rw [map_mul, mul_apply_eq_comp, ha, map_zero]

theorem mahlerAnnihilator_def (f : RatFunc ℚ) :
    (mahlerAnnihilator f : Set (MonoidAlgebra ℤ ℤ⁰)) =
      {r : MonoidAlgebra ℤ ℤ⁰ | mahlerAction r f = 0} := by rfl

@[simp, grind =]
theorem mem_mahlerAnnihilator_iff {f : RatFunc ℚ} {r : MonoidAlgebra ℤ ℤ⁰} :
    r ∈ mahlerAnnihilator f ↔ mahlerAction r f = 0 := Iff.rfl

/-- Canonical element $-1 \in \mathbb{Z}^\circ$. -/
def negOneNonZeroInt : ℤ⁰ := ⟨-1, mem_nonZeroDivisors_of_ne_zero (by decide)⟩

@[simp, grind =]
theorem coe_negOneNonZeroInt : (negOneNonZeroInt : ℤ) = -1 := by rfl

@[simp]
theorem negOneNonZeroInt_mul_self : negOneNonZeroInt * negOneNonZeroInt = 1 :=
  Subtype.ext (by decide)

/-- The anti-inversion symmetry generator $[1] + [-1] \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
noncomputable def invSymmetryPlus : MonoidAlgebra ℤ ℤ⁰ :=
  MonoidAlgebra.single 1 1 + MonoidAlgebra.single negOneNonZeroInt 1

theorem invSymmetryPlus_def :
    invSymmetryPlus = MonoidAlgebra.single 1 1 + MonoidAlgebra.single negOneNonZeroInt 1 := by rfl

/-- The inversion symmetry generator $[1] - [-1] \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
noncomputable def invSymmetryMinus : MonoidAlgebra ℤ ℤ⁰ :=
  MonoidAlgebra.single 1 1 - MonoidAlgebra.single negOneNonZeroInt 1

theorem invSymmetryMinus_def :
    invSymmetryMinus = MonoidAlgebra.single 1 1 - MonoidAlgebra.single negOneNonZeroInt 1 := by rfl

@[simp]
theorem mahlerAction_invSymmetryPlus (f : RatFunc ℚ) :
    mahlerAction invSymmetryPlus f = f + substZPow negOneNonZeroInt f := by
  simp [invSymmetryPlus, map_add]

@[simp]
theorem mahlerAction_invSymmetryMinus (f : RatFunc ℚ) :
    mahlerAction invSymmetryMinus f = f - substZPow negOneNonZeroInt f := by
  simp [invSymmetryMinus, map_sub]


end Papers.arxiv_2606_02324
