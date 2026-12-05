module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Local structure of étale
   algebra", arXiv:2601.04143v1, https://arxiv.org/abs/2601.04143v1. Original paper copyright (c)
   2026 Thierry Coquand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04143.GlobalSpreading
public import Papers.arxiv_2601_04143.FlatUnramified

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Gabber's Lemma, Global Structure of Étale Algebras, and Flat Unramified Algebras

This module formalizes the second half of Section 6, Section 7, and the global theorem of
Section 8 of Thierry Coquand's "Local structure of étale algebra" (`arXiv:2601.04143v1`) in Lean
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04143.isStandardEtale_restrictScalars_of_localizationAway`:
  Gabber's lemma: any standard étale `R[1 / f]`-algebra `A` is also a standard étale
  `R`-algebra.
* `Papers.arxiv_2601_04143.global_structure_etale`:
  Theorem 3: for any étale `R`-algebra `E`, there exist comaximal `s : Fin m → E` and
  `f : Fin m → R` comaximal in `E` such that each `E[1 / s i]` is standard étale over `R`.
* `Papers.arxiv_2601_04143.adjoinRootOneSubXMulCEquivAway`,
  `Papers.arxiv_2601_04143.isStandardEtale_adjoinRoot_one_sub_X_mul_C`,
  `Papers.arxiv_2601_04143.subsingleton_quotient_maximalIdeal_adjoinRoot_one_sub_X_mul_C`, and
  `Papers.arxiv_2601_04143.basic_example_global_cover`:
  Section 7 basic example `E = R[X] / (1 - X t)` over a local ring `(R, m)` with `t ∈ m`.
* `Papers.arxiv_2601_04143.global_structure_of_flat_of_formallyUnramified` and
  `Papers.arxiv_2601_04143.etale_of_flat_of_formallyUnramified`:
  Section 8 global structure theorem and étaleness deduction for finitely presented, formally
  unramified, flat `R`-algebras.

## Source correspondence

* Section 6, Footnote 3 and Theorem 3 (lines 162–174 of `zmt3.tex`):
  `isStandardEtale_restrictScalars_of_localizationAway` and `global_structure_etale`.
* Section 7 (lines 176–183 of `zmt3.tex`):
  `adjoinRootOneSubXMulCEquivAway`, `isStandardEtale_adjoinRoot_one_sub_X_mul_C`,
  `subsingleton_quotient_maximalIdeal_adjoinRoot_one_sub_X_mul_C`, and
  `basic_example_global_cover`.
* Section 8 (lines 186–187 of `zmt3.tex`):
  `global_structure_of_flat_of_formallyUnramified` and `etale_of_flat_of_formallyUnramified`.
-/

public section

namespace Papers.arxiv_2601_04143

open Polynomial

universe u v

/-! ### Section 6: Gabber's lemma and Theorem 3 -/

private lemma exists_pow_mul_eq_algebraMap_finset {R : Type*} [CommRing R] (f : R)
    (s : Finset ℕ) (y : ℕ → Localization.Away f) :
    ∃ (n : ℕ) (a : ℕ → R), ∀ i ∈ s,
      algebraMap R (Localization.Away f) (a i) =
        y i * algebraMap R (Localization.Away f) f ^ n := by
  classical
  have hsurj : ∀ i : ℕ, ∃ (k : ℕ) (r : R),
      y i * algebraMap R (Localization.Away f) f ^ k = algebraMap R (Localization.Away f) r :=
    fun i => IsLocalization.Away.surj f (y i)
  choose k r hr using hsurj
  refine ⟨s.sup k, fun i => r i * f ^ (s.sup k - k i), fun i hi => ?_⟩
  have hle : k i ≤ s.sup k := Finset.le_sup hi
  rw [map_mul, map_pow, ← hr i, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

private lemma coeff_comp_C_mul_X {S : Type*} [CommRing S] (F : S[X]) (r : S) (k : ℕ) :
    (F.comp (C r * X)).coeff k = F.coeff k * r ^ k := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial, C_mul_X_pow_eq_monomial,
      coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

/-- Gabber's lemma: if `A` is a standard étale `R[1 / f]`-algebra, then `A` is also a standard
étale `R`-algebra. -/
theorem isStandardEtale_restrictScalars_of_localizationAway {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (f : R) [Algebra (Localization.Away f) A]
    [IsScalarTower R (Localization.Away f) A] [Algebra.IsStandardEtale (Localization.Away f) A] :
    Algebra.IsStandardEtale R A := by
  let Rf := Localization.Away f
  let u : Rfˣ := (IsLocalization.Away.algebraMap_isUnit f).unit
  have hu_val : (u : Rf) = algebraMap R Rf f := rfl
  obtain ⟨⟨pair⟩⟩ := ‹Algebra.IsStandardEtale Rf A›
  let P : Rf[X] := pair.f
  have hP : P.Monic := pair.monic_f
  let G : Rf[X] := pair.g
  let d : ℕ := P.natDegree
  obtain ⟨n, a, ha⟩ := exists_pow_mul_eq_algebraMap_finset f (Finset.range d) P.coeff
  obtain ⟨m, b, hb⟩ :=
    exists_pow_mul_eq_algebraMap_finset f (Finset.range (G.natDegree + 1)) G.coeff
  let Q : R[X] := X ^ d + ∑ i ∈ Finset.range d, monomial i (a i * f ^ (n * (d - 1 - i)))
  let H : R[X] :=
    ∑ j ∈ Finset.range (G.natDegree + 1), monomial j (b j * f ^ (n * (G.natDegree - j)))
  have hQ_monic : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    intro i hi
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_range.mp hi |>.trans_le hk).ne)]
  have hQ_map : Q.map (algebraMap R Rf) =
      C ((u : Rf) ^ (n * d)) * P.comp (C ((u⁻¹ : Rfˣ) : Rf) ^ n * X) := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← C_pow, coeff_comp_C_mul_X]
    have hQ_coeff : Q.coeff k =
        (X ^ d : R[X]).coeff k +
          ∑ i ∈ Finset.range d, (monomial i (a i * f ^ (n * (d - 1 - i)))).coeff k := by
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    rw [hQ_coeff, map_add, map_sum]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hlt.ne), map_zero,
        zero_add, Finset.sum_eq_single k]
      · have hk : k ∈ Finset.range d := Finset.mem_range.mpr hlt
        have ha_k : algebraMap R Rf (a k) = P.coeff k * (u : Rf) ^ n := by
          simpa [hu_val] using ha k hk
        have hexp_base : 1 + (d - 1 - k) + k = d := by omega
        have hexp : n + n * (d - 1 - k) + n * k = n * d := by
          calc
            n + n * (d - 1 - k) + n * k = n * (1 + (d - 1 - k) + k) := by ring
            _ = n * d := by rw [hexp_base]
        rw [Polynomial.coeff_monomial_same, map_mul, map_pow, ha_k, ← hu_val]
        calc
          P.coeff k * (u : Rf) ^ n * (u : Rf) ^ (n * (d - 1 - k))
              = P.coeff k * (u : Rf) ^ (n + n * (d - 1 - k)) *
                  ((u : Rf) * ((u⁻¹ : Rfˣ) : Rf)) ^ (n * k) := by
                rw [Units.mul_inv, one_pow, mul_one, pow_add, mul_assoc]
          _ = (u : Rf) ^ (n + n * (d - 1 - k) + n * k) *
                (P.coeff k * ((u⁻¹ : Rfˣ) : Rf) ^ (n * k)) := by
                rw [mul_pow, pow_add]; ring
          _ = (u : Rf) ^ (n * d) * (P.coeff k * (((u⁻¹ : Rfˣ) : Rf) ^ n) ^ k) := by
                rw [hexp, ← pow_mul]
      · intro i _ hik
        simp [Polynomial.coeff_monomial, hik]
      · intro hk
        exact (hk (Finset.mem_range.mpr hlt)).elim
    · have hsum : (∑ i ∈ Finset.range d,
          algebraMap R Rf ((monomial i (a i * f ^ (n * (d - 1 - i)))).coeff d)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [Polynomial.coeff_monomial, (Finset.mem_range.mp hi).ne]
      rw [Polynomial.coeff_X_pow_self, map_one, hsum, add_zero, hP.coeff_natDegree, one_mul,
        ← pow_mul, ← mul_pow, Units.mul_inv, one_pow]
    · have hsum : (∑ i ∈ Finset.range d,
          algebraMap R Rf ((monomial i (a i * f ^ (n * (d - 1 - i)))).coeff k)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [Polynomial.coeff_monomial, (Finset.mem_range.mp hi |>.trans hgt).ne]
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hgt.ne'), map_zero,
        hsum, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, mul_zero]
  have hH_map : H.map (algebraMap R Rf) =
      C ((u : Rf) ^ (m + n * G.natDegree)) * G.comp (C ((u⁻¹ : Rfˣ) : Rf) ^ n * X) := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← C_pow, coeff_comp_C_mul_X]
    have hH_coeff : H.coeff k = ∑ j ∈ Finset.range (G.natDegree + 1),
        (monomial j (b j * f ^ (n * (G.natDegree - j)))).coeff k :=
      Polynomial.finsetSum_coeff _ _ k
    rw [hH_coeff, map_sum]
    by_cases hk : k ≤ G.natDegree
    · have hk_mem : k ∈ Finset.range (G.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      rw [Finset.sum_eq_single k]
      · have hb_k : algebraMap R Rf (b k) = G.coeff k * (u : Rf) ^ m := by
          simpa [hu_val] using hb k hk_mem
        have hexp : m + n * (G.natDegree - k) + n * k = m + n * G.natDegree := by
          rw [add_assoc, ← mul_add, Nat.sub_add_cancel hk]
        rw [Polynomial.coeff_monomial_same, map_mul, map_pow, hb_k, ← hu_val]
        calc
          G.coeff k * (u : Rf) ^ m * (u : Rf) ^ (n * (G.natDegree - k))
              = G.coeff k * (u : Rf) ^ (m + n * (G.natDegree - k)) *
                  ((u : Rf) * ((u⁻¹ : Rfˣ) : Rf)) ^ (n * k) := by
                rw [Units.mul_inv, one_pow, mul_one, pow_add, mul_assoc]
          _ = (u : Rf) ^ (m + n * (G.natDegree - k) + n * k) *
                (G.coeff k * ((u⁻¹ : Rfˣ) : Rf) ^ (n * k)) := by
                rw [mul_pow, pow_add]; ring
          _ = (u : Rf) ^ (m + n * G.natDegree) * (G.coeff k * (((u⁻¹ : Rfˣ) : Rf) ^ n) ^ k) := by
                rw [hexp, ← pow_mul]
      · intro j _ hjk
        simp [Polynomial.coeff_monomial, hjk]
      · intro hmem
        exact (hmem hk_mem).elim
    · have hsum : (∑ j ∈ Finset.range (G.natDegree + 1),
          algebraMap R Rf ((monomial j (b j * f ^ (n * (G.natDegree - j)))).coeff k)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_lt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_le.mp hk)
        simp [Polynomial.coeff_monomial, hj_lt.ne]
      rw [hsum, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk), zero_mul, mul_zero]
  let g : R[X] := C f * H
  let B := Localization.Away (AdjoinRoot.mk Q g)
  let x_B : B := algebraMap (AdjoinRoot Q) B (AdjoinRoot.root Q)
  have hx_B_Q : aeval x_B Q = 0 := by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hfg_B : algebraMap R B f * aeval x_B H =
      algebraMap (AdjoinRoot Q) B (AdjoinRoot.mk Q g) := by
    have hof : algebraMap R (AdjoinRoot Q) f = AdjoinRoot.mk Q (C f) := rfl
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq,
      IsScalarTower.algebraMap_apply R (AdjoinRoot Q) B, hof, ← map_mul, ← map_mul]
  have hf_B : IsUnit (algebraMap R B f) :=
    isUnit_of_mul_isUnit_left
      (hfg_B.symm ▸ IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk Q g))
  have hH_B : IsUnit (aeval x_B H) :=
    isUnit_of_mul_isUnit_right
      (hfg_B.symm ▸ IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk Q g))
  let : Algebra Rf B :=
    (IsLocalization.Away.liftAlgHom f (f := Algebra.ofId R B) hf_B).toRingHom.toAlgebra
  have : IsScalarTower R Rf B :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.Away.liftAlgHom f (f := Algebra.ofId R B) hf_B).comp_algebraMap.symm
  let v_B : B := algebraMap Rf B ((u⁻¹ : Rfˣ) : Rf)
  have huv_B : algebraMap R B f * v_B = 1 := by
    rw [IsScalarTower.algebraMap_apply R Rf B f, ← hu_val, ← map_mul, Units.mul_inv, map_one]
  have hvx_B : aeval x_B (C ((u⁻¹ : Rfˣ) : Rf) ^ n * X) = v_B ^ n * x_B := by
    simp [v_B]
  have hP_B : aeval (v_B ^ n * x_B) P = 0 := by
    have h0 : aeval x_B (Q.map (algebraMap R Rf)) = 0 := by
      rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R Rf B).symm, hx_B_Q]
    rw [hQ_map, map_mul, aeval_C, aeval_comp, hvx_B, map_pow, hu_val,
      ← IsScalarTower.algebraMap_apply R Rf B] at h0
    exact (hf_B.pow (n * d)).mul_left_cancel (h0.trans (mul_zero _).symm)
  have hG_B : IsUnit (aeval (v_B ^ n * x_B) G) := by
    have h1 : aeval x_B (H.map (algebraMap R Rf)) = aeval x_B H :=
      (aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R Rf B).symm H x_B).symm
    rw [hH_map, map_mul, aeval_C, aeval_comp, hvx_B] at h1
    exact isUnit_of_mul_isUnit_right (h1 ▸ hH_B)
  let φ_Rf : A →ₐ[Rf] B := (pair.P.lift (v_B ^ n * x_B) ⟨hP_B, hG_B⟩).comp pair.equivRing.toAlgHom
  let φ : A →ₐ[R] B := φ_Rf.restrictScalars R
  have hφ_x : φ pair.x = v_B ^ n * x_B := by
    change φ_Rf pair.x = v_B ^ n * x_B
    have hlx : pair.P.lift (v_B ^ n * x_B) ⟨hP_B, hG_B⟩ pair.P.X = v_B ^ n * x_B :=
      pair.P.lift_X _ _
    dsimp only [φ_Rf]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, StandardEtalePresentation.equivRing_x]
    exact hlx
  let u_A : A := algebraMap R A f
  let v_A : A := algebraMap Rf A ((u⁻¹ : Rfˣ) : Rf)
  have hu_A : IsUnit u_A := by
    dsimp only [u_A]
    rw [IsScalarTower.algebraMap_apply R Rf A f, ← hu_val]
    exact (Units.isUnit u).map _
  have huv_A : u_A * v_A = 1 := by
    dsimp only [u_A, v_A]
    rw [IsScalarTower.algebraMap_apply R Rf A f, ← hu_val, ← map_mul, Units.mul_inv, map_one]
  let y : A := u_A ^ n * pair.x
  have hvy : v_A ^ n * y = pair.x := by
    calc
      v_A ^ n * (u_A ^ n * pair.x) = (u_A * v_A) ^ n * pair.x := by rw [mul_pow]; ring
      _ = pair.x := by rw [huv_A, one_pow, one_mul]
  have hvy_aeval : aeval y (C ((u⁻¹ : Rfˣ) : Rf) ^ n * X) = pair.x := by
    simp [v_A, hvy]
  have hy_Q : aeval y Q = 0 := by
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R Rf A).symm Q y, hQ_map, map_mul,
      aeval_C, aeval_comp, hvy_aeval, pair.hasMap.1, mul_zero]
  have hy_H : IsUnit (aeval y H) := by
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R Rf A).symm H y, hH_map, map_mul,
      aeval_C, aeval_comp, hvy_aeval, map_pow, hu_val, ← IsScalarTower.algebraMap_apply R Rf A]
    exact (hu_A.pow (m + n * G.natDegree)).mul pair.hasMap.2
  let ψ₀ : AdjoinRoot Q →ₐ[R] A :=
    AdjoinRoot.liftAlgHom Q (Algebra.ofId R A) y (by simpa [Polynomial.aeval_def] using hy_Q)
  have hg_unit : IsUnit (ψ₀ (AdjoinRoot.mk Q g)) := by
    have hmk : ψ₀ (AdjoinRoot.mk Q g) = algebraMap R A f * aeval y H := by
      have hof : AdjoinRoot.of Q f = algebraMap R (AdjoinRoot Q) f := rfl
      dsimp only [g]
      rw [map_mul, map_mul, AdjoinRoot.mk_C, hof, AlgHom.commutes, AdjoinRoot.liftAlgHom_mk]
      simp [Polynomial.aeval_def]
    rw [hmk]
    exact hu_A.mul hy_H
  let ψ : B →ₐ[R] A := IsLocalization.Away.liftAlgHom (AdjoinRoot.mk Q g) (f := ψ₀) hg_unit
  have hψ_x : ψ x_B = y := by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact AdjoinRoot.liftAlgHom_root Q (Algebra.ofId R A) y _
  have hφψ : φ.comp ψ = AlgHom.id R B := by
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk Q g))
    apply AdjoinRoot.algHom_ext
    change φ (ψ x_B) = x_B
    rw [hψ_x]
    dsimp only [y, u_A]
    rw [map_mul, map_pow, AlgHom.commutes, hφ_x, ← mul_assoc, ← mul_pow, huv_B, one_pow, one_mul]
  let ψ_Rf : B →ₐ[Rf] A :=
    { __ := ψ
      commutes' := fun z => by
        have hcomp : ψ.toRingHom.comp (algebraMap Rf B) = algebraMap Rf A := by
          apply IsLocalization.ringHom_ext (Submonoid.powers f)
          ext r
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            ← IsScalarTower.algebraMap_apply R Rf B r, ← IsScalarTower.algebraMap_apply R Rf A r,
            ψ.commutes]
        exact RingHom.congr_fun hcomp z }
  have hψφ : ψ.comp φ = AlgHom.id R A := by
    have hcomp_Rf : ψ_Rf.comp φ_Rf = AlgHom.id Rf A := by
      apply pair.hom_ext
      change ψ_Rf (φ_Rf pair.x) = pair.x
      have hφ_Rf_x : φ_Rf pair.x = v_B ^ n * x_B := hφ_x
      rw [hφ_Rf_x, map_mul, map_pow, show ψ_Rf v_B = v_A from ψ_Rf.commutes _,
        show ψ_Rf x_B = y from hψ_x, hvy]
    exact AlgHom.ext (fun z => AlgHom.congr_fun hcomp_Rf z)
  let eqv : B ≃ₐ[R] A := AlgEquiv.ofAlgHom ψ φ hψφ hφψ
  have : Algebra.Etale R Rf := Algebra.Etale.of_isLocalizationAway f
  have : Algebra.Etale R A := Algebra.Etale.comp R Rf A
  have : Algebra.FormallyUnramified R B := Algebra.FormallyUnramified.of_equiv eqv.symm
  have : Algebra.IsStandardEtale R B :=
    isStandardEtale_away_adjoinRoot_of_formallyUnramified hQ_monic g
  exact Algebra.IsStandardEtale.of_equiv eqv

/-- Global structure of étale algebras: for any étale `R`-algebra `E`, there exist comaximal
elements `s : Fin m → E` and `f : Fin m → R` comaximal in `E` such that each `E[1 / s i]` is a
standard étale `R`-algebra. -/
theorem global_structure_etale {R : Type u} {E : Type v} [CommRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] :
    ∃ (m : ℕ) (s : Fin m → E) (f : Fin m → R),
      Ideal.span (Set.range s) = ⊤ ∧
      Ideal.span (Set.range fun i => algebraMap R E (f i)) = ⊤ ∧
      ∀ i, Algebra.IsStandardEtale R (Localization.Away (s i)) := by
  obtain ⟨m, s, f, hs, hf, hcov⟩ := global_structure_etale_away (R := R) (E := E)
  refine ⟨m, s, f, hs, hf, fun i => ?_⟩
  obtain ⟨A, _, _, _, _, hstd, ⟨e⟩⟩ := hcov i
  have : Algebra.IsStandardEtale R A := isStandardEtale_restrictScalars_of_localizationAway (f i)
  exact Algebra.IsStandardEtale.of_equiv e.symm

/-! ### Section 7: Basic example `R[X] / (1 - X t)` -/

/-- The canonical `R`-algebra isomorphism `R[X] / (1 - X t) ≃ₐ[R] R[1 / t]`. -/
noncomputable def adjoinRootOneSubXMulCEquivAway {R : Type*} [CommRing R] (t : R) :
    AdjoinRoot (1 - Polynomial.X * Polynomial.C t) ≃ₐ[R] Localization.Away t := by
  let p := 1 - Polynomial.X * Polynomial.C t
  let x : AdjoinRoot p := AdjoinRoot.root p
  let tInv : Localization.Away t :=
    ((IsLocalization.Away.algebraMap_isUnit t).unit⁻¹ : (Localization.Away t)ˣ)
  have h1 : aeval tInv p = 0 := by
    simp [p, tInv]
  let toLoc : AdjoinRoot p →ₐ[R] Localization.Away t :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R _) tInv (by simpa [Polynomial.aeval_def] using h1)
  have hx_mul : x * algebraMap R (AdjoinRoot p) t = 1 := by
    have hp : aeval x p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_sub, map_one, map_mul, aeval_X, aeval_C, sub_eq_zero] at hp
    exact hp.symm
  have ht_unit : IsUnit (algebraMap R (AdjoinRoot p) t) :=
    IsUnit.of_mul_eq_one_right x hx_mul
  let fromLoc : Localization.Away t →ₐ[R] AdjoinRoot p :=
    IsLocalization.Away.liftAlgHom t (f := Algebra.ofId R (AdjoinRoot p)) ht_unit
  refine AlgEquiv.ofAlgHom toLoc fromLoc ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers t)
    ext
  · apply AdjoinRoot.algHom_ext
    change fromLoc (toLoc x) = x
    have hto : toLoc x = tInv := AdjoinRoot.liftAlgHom_root p (Algebra.ofId R _) tInv _
    rw [hto]
    apply ht_unit.mul_right_cancel
    calc
      fromLoc tInv * algebraMap R (AdjoinRoot p) t
          = fromLoc (tInv * algebraMap R (Localization.Away t) t) := by
            rw [map_mul, AlgHom.commutes]
      _ = 1 := by simp [tInv]
      _ = x * algebraMap R (AdjoinRoot p) t := hx_mul.symm

/-- `R[X] / (1 - X t)` is a standard étale `R`-algebra. -/
theorem isStandardEtale_adjoinRoot_one_sub_X_mul_C {R : Type*} [CommRing R] (t : R) :
    Algebra.IsStandardEtale R (AdjoinRoot (1 - Polynomial.X * Polynomial.C t)) := by
  have : Algebra.IsStandardEtale R (Localization.Away t) :=
    Algebra.IsStandardEtale.of_isLocalizationAway (S := R) t
  exact Algebra.IsStandardEtale.of_equiv (adjoinRootOneSubXMulCEquivAway t).symm

/-- Over a local ring `(R, m)`, if `t ∈ m`, then `E / m E` is trivial for
`E = R[X] / (1 - X t)`. -/
theorem subsingleton_quotient_maximalIdeal_adjoinRoot_one_sub_X_mul_C {R : Type*} [CommRing R]
    [IsLocalRing R] {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R) :
    Subsingleton (AdjoinRoot (1 - Polynomial.X * Polynomial.C t) ⧸
      (IsLocalRing.maximalIdeal R).map
        (algebraMap R (AdjoinRoot (1 - Polynomial.X * Polynomial.C t)))) := by
  let p := 1 - Polynomial.X * Polynomial.C t
  let E := AdjoinRoot p
  let mE := (IsLocalRing.maximalIdeal R).map (algebraMap R E)
  have hx : AdjoinRoot.root p * algebraMap R E t = 1 := by
    have hp : aeval (AdjoinRoot.root p) p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_sub, map_one, map_mul, aeval_X, aeval_C, sub_eq_zero] at hp
    exact hp.symm
  have hone : (1 : E) ∈ mE := by
    rw [← hx]
    exact mE.mul_mem_left _ (Ideal.mem_map_of_mem _ ht)
  rw [Ideal.Quotient.subsingleton_iff]
  exact (Ideal.eq_top_iff_one mE).mpr hone

/-- Comparison of local and global covers for `E = R[X] / (1 - X t)`: for `t ∈ m` in a local
ring `(R, m)`, `E / m E = 0` so the local theorem gives no information, whereas the global cover
holds with the 1-element family `s = ![1]` in `E` and `f = ![t]` in `R`. -/
theorem basic_example_global_cover {R : Type*} [CommRing R] [IsLocalRing R] {t : R}
    (ht : t ∈ IsLocalRing.maximalIdeal R) :
    let E := AdjoinRoot (1 - Polynomial.X * Polynomial.C t)
    let s : Fin 1 → E := ![1]
    let f : Fin 1 → R := ![t]
    Subsingleton (E ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R E)) ∧
    Ideal.span (Set.range s) = ⊤ ∧
    Ideal.span (Set.range fun i => algebraMap R E (f i)) = ⊤ ∧
    Nonempty (E ≃ₐ[R] Localization.Away (f 0)) ∧
    ∀ i, Algebra.IsStandardEtale R (Localization.Away (s i)) := by
  intro E s f
  refine ⟨subsingleton_quotient_maximalIdeal_adjoinRoot_one_sub_X_mul_C ht, ?_, ?_,
    ⟨adjoinRootOneSubXMulCEquivAway t⟩, fun i => ?_⟩
  · exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0, rfl⟩)
  · have hx : AdjoinRoot.root (1 - Polynomial.X * Polynomial.C t) * algebraMap R E t = 1 := by
      have hp : aeval (AdjoinRoot.root (1 - Polynomial.X * Polynomial.C t))
          (1 - Polynomial.X * Polynomial.C t) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [map_sub, map_one, map_mul, aeval_X, aeval_C, sub_eq_zero] at hp
      exact hp.symm
    exact (Ideal.eq_top_iff_one _).mpr (hx ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
  · have : Algebra.IsStandardEtale R E := isStandardEtale_adjoinRoot_one_sub_X_mul_C t
    exact Algebra.IsStandardEtale.of_isLocalizationAway (s i)

/-! ### Section 8: Global structure theorem for flat unramified algebras -/

/-- Global structure of flat unramified algebras: over an arbitrary commutative ring `R`, any
finitely presented, formally unramified, flat `R`-algebra `E` admits comaximal `s : Fin m → E`
and `f : Fin m → R` comaximal in `E` such that each `E[1 / s i]` is standard étale over `R`. -/
theorem global_structure_of_flat_of_formallyUnramified {R : Type u} {E : Type v} [CommRing R]
    [CommRing E] [Algebra R E] [Algebra.FinitePresentation R E]
    [Algebra.FormallyUnramified R E] [Module.Flat R E] :
    ∃ (m : ℕ) (s : Fin m → E) (f : Fin m → R),
      Ideal.span (Set.range s) = ⊤ ∧
      Ideal.span (Set.range fun i => algebraMap R E (f i)) = ⊤ ∧
      ∀ i, Algebra.IsStandardEtale R (Localization.Away (s i)) := by
  obtain ⟨m, s, f, hs, hf, hcov⟩ := global_standardEtale_of_local_atPrime (R := R) (E := E)
    fun q _ => by
      let p := q.comap (algebraMap R E)
      have : p.IsPrime := Ideal.IsPrime.comap (algebraMap R E)
      exact local_structure_of_flat_of_formallyUnramified
  refine ⟨m, s, f, hs, hf, fun i => ?_⟩
  obtain ⟨A, _, _, _, _, hstd, ⟨e⟩⟩ := hcov i
  have : Algebra.IsStandardEtale R A := isStandardEtale_restrictScalars_of_localizationAway (f i)
  exact Algebra.IsStandardEtale.of_equiv e.symm

/-- Any finitely presented, formally unramified, flat `R`-algebra `E` is étale over `R`. -/
theorem etale_of_flat_of_formallyUnramified {R : Type u} {E : Type v} [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.FinitePresentation R E]
    [Algebra.FormallyUnramified R E] [Module.Flat R E] :
    Algebra.Etale R E := by
  obtain ⟨m, s, _, hs, _, hstd⟩ :=
    global_structure_of_flat_of_formallyUnramified (R := R) (E := E)
  have hlocus : Algebra.etaleLocus R E = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro q
    have hex : ∃ i : Fin m, s i ∉ q.asIdeal := by
      by_contra h
      push Not at h
      apply q.isPrime.ne_top
      rw [eq_top_iff, ← hs, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    obtain ⟨i, hi⟩ := hex
    have : Algebra.IsStandardEtale R (Localization.Away (s i)) := hstd i
    have hsub : ↑(PrimeSpectrum.basicOpen (s i)) ⊆ Algebra.etaleLocus R E :=
      Algebra.basicOpen_subset_etaleLocus_iff.mpr inferInstance
    exact hsub hi
  exact Algebra.etaleLocus_eq_univ_iff_etale.mp hlocus

end Papers.arxiv_2601_04143
