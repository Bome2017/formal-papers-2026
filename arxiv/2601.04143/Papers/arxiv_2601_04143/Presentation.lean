module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Local structure of étale
   algebra", arXiv:2601.04143v1, https://arxiv.org/abs/2601.04143v1. Original paper copyright (c)
   2026 Thierry Coquand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04143.ResidueSplitting
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Determinant Nakayama Lifting and Candidate Standard Étale Presentations

This module formalizes Sections 3 and 4 of Thierry Coquand's "Local structure of étale algebra"
(`arXiv:2601.04143v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04143.exists_determinant_mul_adjoin_mem`:
  Given a finite `R`-algebra `B` over a local ring `(R, m)`, an element `y : B`, and a lift
  `eLift ∈ R[y]` satisfying `eLift * B ⊆ R[y] + mB`, constructs the determinant element
  `p ∈ R[y]` via Cramer's rule such that `p * B ⊆ R[y]`, `p ≡ eLift ^ m (mod mB)` for `m > 0`,
  and `R[y][1 / p] → B[1 / p]` is bijective.
* `Papers.arxiv_2601_04143.quotientLocalizationAwayEquiv`:
  Canonical `ResidueField R`-algebra isomorphism `(C / mC)[1 / gBar] ≃ₐ[k] C[1 / g] / m C[1 / g]`.
* `Papers.arxiv_2601_04143.exists_residually_comaximal_away_algEquiv_adjoin`:
  Refines the residue-field splitting so that for a finite-type formally unramified `R`-algebra
  `E` over a local ring `R`, there exist residually comaximal `t : Fin n → E` such that each
  `E[1 / t i]` is isomorphic to `R[y][1 / G(y)]` with `R[y]` finite over `R` and
  `(R[y] / m R[y])[1 / G(y)] ≃ AdjoinRoot p` for a monic separable `p` with `p.coeff 0 ≠ 0`.
* `Papers.arxiv_2601_04143.exists_monic_dvd_residue_pow_mul`:
  Degree-stabilization construction via Nakayama's lemma producing a monic polynomial `Q : R[X]`
  vanishing at `y` whose residue in `k[X]` divides `Ḡ ^ n * p`.
* `Papers.arxiv_2601_04143.candidateSurjection`:
  The canonical `R`-algebra homomorphism `(R[X] / (Q))[1 / G] →ₐ[R] C[1 / G(y)]`.
* `Papers.arxiv_2601_04143.candidateSurjection_surjective_and_residue_bijective`:
  Proves `candidateSurjection` is surjective and induces a bijection modulo `m`.
* `Papers.arxiv_2601_04143.exists_candidate_surjection_of_unramified`:
  Combines the local reductions to produce residually comaximal `t : Fin n → E` together with
  monic `Q`, `G : R[X]` and surjective `R`-algebra homomorphisms
  `u : Localization.Away (AdjoinRoot.mk Q G) →ₐ[R] Localization.Away (t i)` inducing
  isomorphisms modulo `m`.

## Source correspondence

* Section 3 (`sec:3`, Footnote 1, lines 86–97 of `zmt3.tex`):
  `exists_determinant_mul_adjoin_mem` and `exists_residually_comaximal_away_algEquiv_adjoin`.
* Section 4 (`sec:4`, lines 99–125 of `zmt3.tex`):
  `exists_monic_dvd_residue_pow_mul`, `candidateSurjection`,
  `candidateSurjection_surjective_and_residue_bijective`, and
  `exists_candidate_surjection_of_unramified`.
-/

public section

namespace Papers.arxiv_2601_04143

open Polynomial
open scoped Matrix Papers.arxiv_2601_04143

/-! ### Section 3: Determinant Nakayama lifting and monogenic local reductions -/

private noncomputable def quotientMaximalIdealMap {R A B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B) :
    (A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) →ₐ[IsLocalRing.ResidueField R]
      (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) where
  __ := Ideal.quotientMap ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) f.toRingHom (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    simp)
  commutes' r := by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    change Ideal.quotientMap _ f.toRingHom _ (Ideal.Quotient.mk _ (algebraMap R A r)) =
      Ideal.Quotient.mk _ (algebraMap R B r)
    rw [Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes]

private lemma quotient_awayMap_bijective_of_awayMap_bijective {R B E : Type*} [CommRing R]
    [IsLocalRing R] [CommRing B] [Algebra R B] [CommRing E] [Algebra R E] (f : B →ₐ[R] E)
    (s₀ : B) (hbij : Function.Bijective (Localization.awayMap f.toRingHom s₀)) :
    let m := IsLocalRing.maximalIdeal R
    let mB := m.map (algebraMap R B)
    let mE := m.map (algebraMap R E)
    have hmBE : mB ≤ mE.comap f.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
      simp [mE]
    let fBar := Ideal.quotientMap mE f.toRingHom hmBE
    Function.Bijective (Localization.awayMap fBar (Ideal.Quotient.mk mB s₀)) := by
  intro m mB mE hmBE fBar
  refine ⟨?_, ?_⟩
  · rw [Localization.awayMap_injective_iff]
    intro aBar haBar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective aBar
    have haE : f a ∈ mE := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [fBar] using haBar
    have hlift : ∀ x ∈ mE, ∃ N : ℕ, ∃ b ∈ mB, f s₀ ^ N * x = f b := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨r, hr, rfl⟩
        exact ⟨0, algebraMap R B r, Ideal.mem_map_of_mem _ hr, by simp⟩
      · exact ⟨0, 0, mB.zero_mem, by simp⟩
      · rintro x₁ x₂ _ _ ⟨N₁, b₁, hb₁, h₁⟩ ⟨N₂, b₂, hb₂, h₂⟩
        refine ⟨N₁ + N₂, s₀ ^ N₂ * b₁ + s₀ ^ N₁ * b₂,
          mB.add_mem (mB.mul_mem_left _ hb₁) (mB.mul_mem_left _ hb₂), ?_⟩
        simp only [map_add, map_mul, map_pow]
        calc
          f s₀ ^ (N₁ + N₂) * (x₁ + x₂)
            = f s₀ ^ N₂ * (f s₀ ^ N₁ * x₁) + f s₀ ^ N₁ * (f s₀ ^ N₂ * x₂) := by ring
          _ = f s₀ ^ N₂ * f b₁ + f s₀ ^ N₁ * f b₂ := by rw [h₁, h₂]
      · rintro e x _ ⟨N₁, b₁, hb₁, h₁⟩
        obtain ⟨be, N₂, hbe⟩ := Localization.awayMap_surjective_iff.mp hbij.2 e
        refine ⟨N₁ + N₂, be * b₁, mB.mul_mem_left _ hb₁, ?_⟩
        have hbe' : f be = f s₀ ^ N₂ * e := hbe
        simp only [map_mul, smul_eq_mul]
        calc
          f s₀ ^ (N₁ + N₂) * (e * x)
            = (f s₀ ^ N₂ * e) * (f s₀ ^ N₁ * x) := by ring
          _ = f be * f b₁ := by rw [hbe', h₁]
    obtain ⟨N, b, hb, hEq⟩ := hlift (f a) haE
    have hzero : f (s₀ ^ N * a - b) = 0 := by
      rw [map_sub, map_mul, map_pow, hEq, sub_self]
    obtain ⟨M, hM⟩ := Localization.awayMap_injective_iff.mp hbij.1 _ hzero
    refine ⟨M + N, ?_⟩
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hmul : s₀ ^ (M + N) * a = s₀ ^ M * b := by
      rw [mul_sub, ← mul_assoc, ← pow_add] at hM
      exact sub_eq_zero.mp hM
    rw [hmul]
    exact mB.mul_mem_left _ hb
  · rw [Localization.awayMap_surjective_iff]
    intro eBar
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective eBar
    obtain ⟨b, N, hb⟩ := Localization.awayMap_surjective_iff.mp hbij.2 e
    refine ⟨Ideal.Quotient.mk mB b, N, ?_⟩
    have hb' : f b = f s₀ ^ N * e := hb
    change Ideal.Quotient.mk mE (f b) =
      (Ideal.Quotient.mk mE (f s₀)) ^ N * Ideal.Quotient.mk mE e
    rw [hb', map_mul, map_pow]

private noncomputable def algEquivAwayOfAlgEquiv {R A B : Type*} [CommSemiring R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    Localization.Away a ≃ₐ[R] Localization.Away (e a) :=
  have H : (Submonoid.powers a).map e.toRingEquiv.toMonoidHom = Submonoid.powers (e a) :=
    Submonoid.map_powers e.toRingEquiv.toMonoidHom a
  { __ := IsLocalization.ringEquivOfRingEquiv (Localization.Away a) (Localization.Away (e a))
      e.toRingEquiv H
    commutes' := fun r => by
      change IsLocalization.ringEquivOfRingEquiv (Localization.Away a) (Localization.Away (e a))
          e.toRingEquiv H (algebraMap R (Localization.Away a) r) =
        algebraMap R (Localization.Away (e a)) r
      rw [IsScalarTower.algebraMap_apply R A (Localization.Away a),
        IsLocalization.ringEquivOfRingEquiv_eq]
      change algebraMap B (Localization.Away (e a)) (e (algebraMap R A r)) =
        algebraMap R (Localization.Away (e a)) r
      rw [e.commutes, ← IsScalarTower.algebraMap_apply R B (Localization.Away (e a))] }

private lemma algEquivAwayOfAlgEquiv_algebraMap {R A B : Type*} [CommSemiring R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a x : A) :
    algEquivAwayOfAlgEquiv e a (algebraMap A (Localization.Away a) x) =
      algebraMap B (Localization.Away (e a)) (e x) := by
  have H : (Submonoid.powers a).map e.toRingEquiv.toMonoidHom = Submonoid.powers (e a) :=
    Submonoid.map_powers e.toRingEquiv.toMonoidHom a
  exact IsLocalization.ringEquivOfRingEquiv_eq H x

private noncomputable def algEquivAwayOfAlgEquivEq {R A B : Type*} [CommSemiring R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) (b : B)
    (hab : e a = b) : Localization.Away a ≃ₐ[R] Localization.Away b := by
  subst hab
  exact algEquivAwayOfAlgEquiv e a

private noncomputable def quotientAlgEquivOfAlgEquiv {R A B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) :
    (A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) ≃ₐ[IsLocalRing.ResidueField R]
      (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) := by
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let mA := m.map (algebraMap R A)
  let mB := m.map (algebraMap R B)
  have hcomp : (e.toRingEquiv : A →+* B).comp (algebraMap R A) = algebraMap R B := by
    ext r
    exact e.commutes r
  have hm : mB = mA.map (e.toRingEquiv : A →+* B) := by
    rw [Ideal.map_map, hcomp]
  refine
    { __ := Ideal.quotientEquiv mA mB e.toRingEquiv hm
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
        change Ideal.quotientEquiv mA mB e.toRingEquiv hm
            (Ideal.Quotient.mk mA (algebraMap R A r)) =
          Ideal.Quotient.mk mB (algebraMap R B r)
        rw [Ideal.quotientEquiv_mk]
        change Ideal.Quotient.mk mB (e (algebraMap R A r)) =
          Ideal.Quotient.mk mB (algebraMap R B r)
        rw [e.commutes] }

private noncomputable def awayQuotientAlgEquivOfAlgEquiv {R A B : Type*} [CommRing R]
    [IsLocalRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B)
    (a : A) (b : B) (hab : e a = b) :
    Localization.Away (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R A)) a)
      ≃ₐ[IsLocalRing.ResidueField R]
    Localization.Away (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) b) :=
  let q := quotientAlgEquivOfAlgEquiv e
  algEquivAwayOfAlgEquivEq q _ _ (by subst hab; rfl)

private lemma awayQuotientAlgEquivOfAlgEquiv_algebraMap {R A B : Type*} [CommRing R]
    [IsLocalRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B)
    (a : A) (b : B) (hab : e a = b) (x : A) :
    awayQuotientAlgEquivOfAlgEquiv e a b hab
        (algebraMap (A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) _
          (Ideal.Quotient.mk _ x)) =
      algebraMap (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) _
        (Ideal.Quotient.mk _ (e x)) := by
  subst hab
  exact algEquivAwayOfAlgEquiv_algebraMap (quotientAlgEquivOfAlgEquiv e)
    (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ x)

private lemma algEquiv_aeval_eq_zero {k L₁ L₂ : Type*} [CommRing k] [CommRing L₁] [CommRing L₂]
    [Algebra k L₁] [Algebra k L₂] (e : L₁ ≃ₐ[k] L₂) (x : L₁) (y₂ : L₂) (hy₂ : e x = y₂)
    (p : k[X]) (h : aeval x p = 0) : aeval y₂ p = 0 := by
  subst hy₂
  change aeval (e.toAlgHom x) p = 0
  rw [aeval_algHom_apply, h, map_zero]

private lemma algEquiv_adjoinRoot_liftAlgHom_bijective {k L₁ L₂ : Type*} [CommRing k]
    [CommRing L₁] [CommRing L₂] [Algebra k L₁] [Algebra k L₂] (e : L₁ ≃ₐ[k] L₂) (x : L₁)
    (y₂ : L₂) (hy₂ : e x = y₂) (p : k[X]) (hx : aeval x p = 0)
    (hbij : Function.Bijective (AdjoinRoot.liftAlgHom p (Algebra.ofId k L₁) x (by
      change p.eval₂ (algebraMap k L₁) x = 0
      rw [← Polynomial.aeval_def]
      exact hx))) :
    Function.Bijective (AdjoinRoot.liftAlgHom p (Algebra.ofId k L₂) y₂ (by
      change p.eval₂ (algebraMap k L₂) y₂ = 0
      rw [← Polynomial.aeval_def]
      exact algEquiv_aeval_eq_zero e x y₂ hy₂ p hx)) := by
  subst hy₂
  have hcomp :
      e.toAlgHom.comp (AdjoinRoot.liftAlgHom p (Algebra.ofId k L₁) x (by
        change p.eval₂ (algebraMap k L₁) x = 0
        rw [← Polynomial.aeval_def]
        exact hx)) =
      AdjoinRoot.liftAlgHom p (Algebra.ofId k L₂) (e x) (by
        change p.eval₂ (algebraMap k L₂) (e x) = 0
        rw [← Polynomial.aeval_def]
        exact algEquiv_aeval_eq_zero e x (e x) rfl p hx) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root]
    rfl
  rw [← hcomp]
  exact e.bijective.comp hbij

private lemma algHom_map_ideal_le_comap {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (I : Ideal R) :
    I.map (algebraMap R A) ≤ (I.map (algebraMap R B)).comap f.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  have hcomp : f.toRingHom.comp (algebraMap R A) = algebraMap R B := by
    ext x
    exact f.commutes x
  rw [hcomp]

private lemma bijective_quotientMap_comp_algEquiv {R S E₁ E₂ : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [Algebra R S] [CommRing E₁] [Algebra R E₁]
    [CommRing E₂] [Algebra R E₂] (u₀ : S →ₐ[R] E₁) (e : E₁ ≃ₐ[R] E₂)
    (hm₀ : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≤
      ((IsLocalRing.maximalIdeal R).map (algebraMap R E₁)).comap u₀.toRingHom)
    (hbij : Function.Bijective (Ideal.quotientMap
      (I := (IsLocalRing.maximalIdeal R).map (algebraMap R S))
      ((IsLocalRing.maximalIdeal R).map (algebraMap R E₁)) u₀.toRingHom hm₀)) :
    Function.Bijective (Ideal.quotientMap
      (I := (IsLocalRing.maximalIdeal R).map (algebraMap R S))
      ((IsLocalRing.maximalIdeal R).map (algebraMap R E₂))
      (e.toAlgHom.comp u₀).toRingHom
      (algHom_map_ideal_le_comap (e.toAlgHom.comp u₀) (IsLocalRing.maximalIdeal R))) := by
  let m := IsLocalRing.maximalIdeal R
  let qLoc := quotientAlgEquivOfAlgEquiv e
  have hbar_eq :
      (Ideal.quotientMap (I := m.map (algebraMap R S)) (m.map (algebraMap R E₂))
          (e.toAlgHom.comp u₀).toRingHom
          (algHom_map_ideal_le_comap (e.toAlgHom.comp u₀) m) :
          S ⧸ m.map (algebraMap R S) → E₂ ⧸ m.map (algebraMap R E₂)) =
        qLoc ∘ Ideal.quotientMap (I := m.map (algebraMap R S))
          (m.map (algebraMap R E₁)) u₀.toRingHom hm₀ := by
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x
    rw [← hy, Function.comp_apply, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    rfl
  rw [hbar_eq]
  exact qLoc.bijective.comp hbij

private noncomputable def awayAlgEquivOfIsUnitMul {A : Type*} [CommRing A] (g e s : A)
    (hg : g = e ^ 2 * s) (he_s : IsUnit (algebraMap A (Localization.Away s) e))
    (hloc : Localization.Away e ≃ₐ[A] Localization.Away s) :
    Localization.Away g ≃ₐ[A] Localization.Away e := by
  subst hg
  have hu_es : IsUnit (algebraMap A (Localization.Away s) (e ^ 2 * s)) := by
    rw [map_mul, map_pow]
    exact (he_s.pow 2).mul (IsLocalization.Away.algebraMap_isUnit s)
  have hu_s : IsUnit (algebraMap A (Localization.Away (e ^ 2 * s)) s) :=
    IsLocalization.Away.isUnit_of_dvd (e ^ 2 * s) (dvd_mul_left s (e ^ 2))
  let φ : Localization.Away (e ^ 2 * s) →ₐ[A] Localization.Away s :=
    IsLocalization.Away.liftAlgHom (e ^ 2 * s) (f := Algebra.ofId A (Localization.Away s)) hu_es
  let ψ : Localization.Away s →ₐ[A] Localization.Away (e ^ 2 * s) :=
    IsLocalization.Away.liftAlgHom s (f := Algebra.ofId A (Localization.Away (e ^ 2 * s))) hu_s
  let eq1 : Localization.Away (e ^ 2 * s) ≃ₐ[A] Localization.Away s := by
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · apply AlgHom.toRingHom_injective
      exact IsLocalization.ringHom_ext (.powers s) (by ext x; simp [φ, ψ])
    · apply AlgHom.toRingHom_injective
      exact IsLocalization.ringHom_ext (.powers (e ^ 2 * s)) (by ext x; simp [φ, ψ])
  exact eq1.trans hloc.symm

private noncomputable def quotientLocalizationAwayMap₀ {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] (g : C) :
    (C ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R C)) →ₐ[IsLocalRing.ResidueField R]
      (Localization.Away g ⧸
        (IsLocalRing.maximalIdeal R).map (algebraMap R (Localization.Away g))) :=
  let m := IsLocalRing.maximalIdeal R
  let mC := m.map (algebraMap R C)
  let E' := Localization.Away g
  let mE' := m.map (algebraMap R E')
  have hmCE : mC ≤ mE'.comap (algebraMap C E') := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← IsScalarTower.algebraMap_eq R C E']
  { __ := Ideal.quotientMap mE' (algebraMap C E') hmCE
    commutes' := fun r => by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
      change Ideal.quotientMap mE' (algebraMap C E') hmCE
          (Ideal.Quotient.mk mC (algebraMap R C r)) =
        Ideal.Quotient.mk mE' (algebraMap R E' r)
      rw [Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply R C E'] }

private noncomputable def quotientLocalizationAwayMap {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] (g : C) :
    Localization.Away
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) g) →ₐ[
        IsLocalRing.ResidueField R]
      (Localization.Away g ⧸
        (IsLocalRing.maximalIdeal R).map (algebraMap R (Localization.Away g))) :=
  IsLocalization.Away.liftAlgHom
    (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) g)
    (f := quotientLocalizationAwayMap₀ g)
    (by
      change IsUnit (Ideal.Quotient.mk _ (algebraMap C (Localization.Away g) g))
      exact (IsLocalization.Away.algebraMap_isUnit g).map (Ideal.Quotient.mk _))

private lemma quotientLocalizationAwayMap_algebraMap {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] (g c : C) :
    let mC := (IsLocalRing.maximalIdeal R).map (algebraMap R C)
    let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R (Localization.Away g))
    quotientLocalizationAwayMap (R := R) g
      (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
        (Ideal.Quotient.mk mC c)) =
      Ideal.Quotient.mk mE' (algebraMap C (Localization.Away g) c) := by
  intro mC mE'
  dsimp only [mC, mE']
  rw [quotientLocalizationAwayMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

/-- Canonical `ResidueField R`-algebra isomorphism between `(C / mC)[1 / gBar]` and
`C[1 / g] / m C[1 / g]`. -/
noncomputable def quotientLocalizationAwayEquiv {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] (g : C) :
    Localization.Away
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) g) ≃ₐ[
        IsLocalRing.ResidueField R]
      (Localization.Away g ⧸
        (IsLocalRing.maximalIdeal R).map (algebraMap R (Localization.Away g))) := by
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let mC := m.map (algebraMap R C)
  let E' := Localization.Away g
  let mE' := m.map (algebraMap R E')
  let φ := quotientLocalizationAwayMap (R := R) g
  let qC : C →ₐ[R] Localization.Away (Ideal.Quotient.mk mC g) :=
    (IsScalarTower.toAlgHom R (C ⧸ mC) _).comp (Ideal.Quotient.mkₐ R mC)
  have hunit_qC : IsUnit (qC g) := by
    change IsUnit (algebraMap (C ⧸ mC) _ (Ideal.Quotient.mk mC g))
    exact IsLocalization.Away.algebraMap_isUnit _
  let ψ₀ : E' →ₐ[R] Localization.Away (Ideal.Quotient.mk mC g) :=
    IsLocalization.Away.liftAlgHom g (f := qC) hunit_qC
  have hmE'_le : ∀ x ∈ mE', ψ₀.toRingHom x = 0 := by
    intro x hx
    change x ∈ RingHom.ker ψ₀.toRingHom
    rw [← SetLike.mem_coe]
    have hker : mE' ≤ RingHom.ker ψ₀.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ₀.commutes]
      change algebraMap R (Localization.Away (Ideal.Quotient.mk mC g)) r = 0
      rw [IsScalarTower.algebraMap_apply R k _]
      have hr0 : IsLocalRing.residue R r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      change algebraMap k _ (IsLocalRing.residue R r) = 0
      rw [hr0, map_zero]
    exact hker hx
  let ψ : E' ⧸ mE' →ₐ[k] Localization.Away (Ideal.Quotient.mk mC g) :=
    { __ := Ideal.Quotient.lift mE' ψ₀.toRingHom hmE'_le
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
        change Ideal.Quotient.lift mE' ψ₀.toRingHom hmE'_le
            (Ideal.Quotient.mk mE' (algebraMap R E' r)) =
          algebraMap k _ (IsLocalRing.residue R r)
        rw [Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ₀.commutes,
          IsScalarTower.algebraMap_apply R k _]
        rfl }
  have hψ₀_eq : ∀ c : C, ψ₀ (algebraMap C E' c) = qC c := fun c =>
    IsLocalization.Away.lift_eq g hunit_qC c
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (.powers g)
    ext c
    change φ (ψ (Ideal.Quotient.mk mE' (algebraMap C E' c))) =
      Ideal.Quotient.mk mE' (algebraMap C E' c)
    rw [show ψ (Ideal.Quotient.mk mE' (algebraMap C E' c)) =
      ψ₀ (algebraMap C E' c) from Ideal.Quotient.lift_mk mE' _ hmE'_le, hψ₀_eq c]
    exact quotientLocalizationAwayMap_algebraMap g c
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (Ideal.Quotient.mk mC g))
    apply Ideal.Quotient.ringHom_ext
    ext c
    change ψ (φ (algebraMap (C ⧸ mC) _ (Ideal.Quotient.mk mC c))) =
      algebraMap (C ⧸ mC) _ (Ideal.Quotient.mk mC c)
    rw [show φ (algebraMap (C ⧸ mC) _ (Ideal.Quotient.mk mC c)) =
      Ideal.Quotient.mk mE' (algebraMap C E' c) from quotientLocalizationAwayMap_algebraMap g c]
    rw [show ψ (Ideal.Quotient.mk mE' (algebraMap C E' c)) =
      ψ₀ (algebraMap C E' c) from Ideal.Quotient.lift_mk mE' _ hmE'_le, hψ₀_eq c]
    rfl

/-- Compatibility of `quotientLocalizationAwayEquiv` with the canonical maps from `C`. -/
@[simp]
theorem quotientLocalizationAwayEquiv_algebraMap {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] (g c : C) :
    let mC := (IsLocalRing.maximalIdeal R).map (algebraMap R C)
    let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R (Localization.Away g))
    quotientLocalizationAwayEquiv (R := R) g
      (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
        (Ideal.Quotient.mk mC c)) =
      Ideal.Quotient.mk mE' (algebraMap C (Localization.Away g) c) :=
  quotientLocalizationAwayMap_algebraMap g c

/-- Determinant Nakayama lifting: if `B` is module-finite over a local ring `(R, m)` and
`eLift ∈ R[y]` satisfies `eLift * B ⊆ R[y] + mB`, then the determinant `p ∈ R[y]` built from a
finite `R`-generating family `b : Fin m → B` (`m > 0`) satisfies `p * B ⊆ R[y]`,
`p ≡ eLift ^ m (mod mB)`, and `R[y][1 / p] → B[1 / p]` is bijective. -/
theorem exists_determinant_mul_adjoin_mem {R B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] (y : B)
    (eLift : Algebra.adjoin R ({y} : Set B))
    (hmod : ∀ b : B, ∃ q ∈ Algebra.adjoin R ({y} : Set B),
      (eLift : B) * b - q ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) :
    ∃ (p : Algebra.adjoin R ({y} : Set B)) (m : ℕ), 0 < m ∧
      (∀ b : B, (p : B) * b ∈ Algebra.adjoin R ({y} : Set B)) ∧
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) (p : B) =
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B))
          (eLift : B)) ^ m ∧
      Function.Bijective
        (Localization.awayMap (Algebra.adjoin R ({y} : Set B)).val.toRingHom p) := by
  classical
  let C := Algebra.adjoin R ({y} : Set B)
  let maxId := IsLocalRing.maximalIdeal R
  let mB := maxId.map (algebraMap R B)
  obtain ⟨s₀, hs₀⟩ := Module.Finite.fg_top (R := R) (M := B)
  let s : Finset B := insert 1 s₀
  have hs_span : Submodule.span R (s : Set B) = ⊤ := by
    rw [eq_top_iff, ← hs₀]
    exact Submodule.span_mono (Finset.subset_insert 1 s₀)
  let m : ℕ := s.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨1, Finset.mem_insert_self 1 s₀⟩
  let eIdx : s ≃ Fin m := Finset.equivFin s
  let b : Fin m → B := fun j => (eIdx.symm j : B)
  have hb_span : Submodule.span R (Set.range b) = ⊤ := by
    have hrange : Set.range b = (s : Set B) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, b]
      constructor
      · rintro ⟨j, rfl⟩
        exact (eIdx.symm j).2
      · intro hx
        exact ⟨eIdx ⟨x, hx⟩, by simp⟩
    rw [hrange]
    exact hs_span
  have hrel : ∀ j : Fin m, ∃ (q : C) (μ : Fin m → R),
      (∀ l, μ l ∈ maxId) ∧ (eLift : B) * b j = (q : B) + ∑ l : Fin m, μ l • b l := by
    intro j
    obtain ⟨q, hq_mem, hq_diff⟩ := hmod (b j)
    have hmem_smul : (eLift : B) * b j - q ∈ maxId • Submodule.span R (Set.range b) := by
      rw [hb_span, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      exact hq_diff
    obtain ⟨a, ha_mem, ha_sum⟩ :=
      (Submodule.mem_ideal_smul_span_iff_exists_sum maxId b _).mp hmem_smul
    refine ⟨⟨q, hq_mem⟩, fun l => a l, ha_mem, ?_⟩
    have ha_sum' : (∑ l : Fin m, a l • b l) = (eLift : B) * b j - q := by
      simpa [Finsupp.sum_fintype] using ha_sum
    rw [ha_sum', add_sub_cancel]
  choose q μ hμ_mem hμ_eq using hrel
  let M : Matrix (Fin m) (Fin m) C :=
    Matrix.diagonal (fun _ => eLift) - Matrix.of (fun j l => algebraMap R C (μ j l))
  let p : C := M.det
  have hp_gen : ∀ j : Fin m, (p : B) * b j ∈ C := by
    intro j
    let MB : Matrix (Fin m) (Fin m) B := C.val.toRingHom.mapMatrix M
    have hMv : MB *ᵥ b = fun k => (q k : B) := by
      ext k
      simp only [MB, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, M, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.of_apply, map_sub, apply_ite C.val, map_zero]
      have hsub : (∑ l : Fin m,
          ((if k = l then (eLift : B) else 0) - algebraMap R B (μ k l)) * b l) =
          (eLift : B) * b k - ∑ l : Fin m, μ k l • b l := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Algebra.smul_def]
      change (∑ l : Fin m,
          ((if k = l then (eLift : B) else 0) - algebraMap R B (μ k l)) * b l) = (q k : B)
      rw [hsub, hμ_eq k, add_sub_cancel_right]
    have hCramer : (MB.det • b) j = (MB.adjugate *ᵥ (MB *ᵥ b)) j := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdet : MB.det = (p : B) := (C.val.toRingHom.map_det M).symm
    have hadj : MB.adjugate = C.val.toRingHom.mapMatrix M.adjugate :=
      (C.val.toRingHom.map_adjugate M).symm
    rw [hdet, Pi.smul_apply, smul_eq_mul] at hCramer
    rw [hCramer, hMv, hadj]
    change (∑ l : Fin m, (C.val.toRingHom (M.adjugate j l)) * (q l : B)) ∈ C
    exact C.sum_mem fun l _ => C.mul_mem (M.adjugate j l).2 (q l).2
  have hp_all : ∀ b₀ : B, (p : B) * b₀ ∈ C := by
    intro b₀
    have hb₀ : b₀ ∈ Submodule.span R (Set.range b) := by
      rw [hb_span]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hb₀
    rw [← hc, Finset.mul_sum]
    refine C.sum_mem fun j _ => ?_
    rw [Algebra.mul_smul_comm]
    exact C.smul_mem (hp_gen j) (c j)
  refine ⟨p, m, hm_pos, hp_all, ?_, ?_⟩
  · let π : B →+* B ⧸ mB := Ideal.Quotient.mk mB
    have hM_map : (π.comp C.val.toRingHom).mapMatrix M =
        Matrix.diagonal (fun _ => π (eLift : B)) := by
      ext j l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, M, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.of_apply, map_sub]
      have hzero : π (algebraMap R B (μ j l)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (hμ_mem j l))
      by_cases hjl : j = l
      · subst hjl
        simp [hzero]
      · simp [hjl, hzero]
    have hdet' : π (C.val.toRingHom p) = ((π.comp C.val.toRingHom).mapMatrix M).det :=
      (π.comp C.val.toRingHom).map_det M
    change π (C.val.toRingHom p) = π (eLift : B) ^ m
    rw [hdet', hM_map, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  · refine ⟨IsLocalization.map_injective_of_injective _ _ _ Subtype.val_injective, ?_⟩
    rw [Localization.awayMap_surjective_iff]
    intro b₀
    refine ⟨⟨(p : B) * b₀, hp_all b₀⟩, 1, ?_⟩
    change (p : B) * b₀ = (p : B) ^ 1 * b₀
    rw [pow_one]

private theorem exists_residually_comaximal_away_algEquiv_adjoin_res {R B CB C : Type*}
    [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B] [CommRing CB] [Algebra R CB]
    [CommRing C] [Algebra R C] (fCB : CB →ₐ[R] B) (eCB : CB ≃ₐ[R] C)
    (yCB : CB) (gB : CB) (yC : C) (gC : C) (yB gB_elem : B)
    (heCB_gB : eCB gB = gC) (heCB_yB : eCB yCB = yC)
    (hfCB_y : fCB yCB = yB) (hfCB_g : fCB gB = gB_elem)
    (hbij_gB_B : Function.Bijective (Localization.awayMap fCB.toRingHom gB))
    (p : (IsLocalRing.ResidueField R)[X])
    (e sBar : B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B))
    (hgB_bar : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) gB_elem =
      e ^ 2 * sBar)
    (he_unit_sBar : IsUnit (algebraMap _ (Localization.Away sBar) e))
    (hloc_e : Localization.Away e ≃ₐ[B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)]
      Localization.Away sBar)
    (hy_e : aeval (algebraMap _ (Localization.Away e)
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) yB)) p = 0)
    (hbij_p_e : Function.Bijective (AdjoinRoot.liftAlgHom p
      (Algebra.ofId (IsLocalRing.ResidueField R) (Localization.Away e))
      (algebraMap _ (Localization.Away e)
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) yB))
      (by
        change p.eval₂ (algebraMap (IsLocalRing.ResidueField R) (Localization.Away e)) _ = 0
        rw [← Polynomial.aeval_def]
        exact hy_e))) :
    let mC := (IsLocalRing.maximalIdeal R).map (algebraMap R C)
    ∃ hy : aeval (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
      (Ideal.Quotient.mk mC yC)) p = 0,
      Function.Bijective (AdjoinRoot.liftAlgHom p
        (Algebra.ofId (IsLocalRing.ResidueField R)
          (Localization.Away (Ideal.Quotient.mk mC gC)))
        (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
          (Ideal.Quotient.mk mC yC))
        (by
          change p.eval₂ (algebraMap _ _) _ = 0
          rw [← Polynomial.aeval_def]
          exact hy)) := by
  classical
  subst hfCB_g hfCB_y
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let mB := m.map (algebraMap R B)
  let A := B ⧸ mB
  let mC := m.map (algebraMap R C)
  let mCB := m.map (algebraMap R CB)
  let eq_q_C_CB :
      Localization.Away (Ideal.Quotient.mk mC gC) ≃ₐ[k]
        Localization.Away (Ideal.Quotient.mk mCB gB) :=
    awayQuotientAlgEquivOfAlgEquiv eCB.symm gC gB (eCB.symm_apply_eq.mpr heCB_gB.symm)
  let fBar_CB : CB ⧸ mCB →ₐ[k] A := quotientMaximalIdealMap fCB
  have hbij_q_CB_B :
      Function.Bijective (Localization.awayMap fBar_CB.toRingHom (Ideal.Quotient.mk mCB gB)) :=
    quotient_awayMap_bijective_of_awayMap_bijective fCB gB hbij_gB_B
  let eq_q_CB_B :
      Localization.Away (Ideal.Quotient.mk mCB gB) ≃ₐ[k]
        Localization.Away (Ideal.Quotient.mk mB (fCB gB)) :=
    AlgEquiv.ofBijective (Localization.awayMapₐ fBar_CB (Ideal.Quotient.mk mCB gB)) hbij_q_CB_B
  let eq_B_e :
      Localization.Away (Ideal.Quotient.mk mB (fCB gB)) ≃ₐ[k] Localization.Away e :=
    (awayAlgEquivOfIsUnitMul (Ideal.Quotient.mk mB (fCB gB)) e sBar hgB_bar he_unit_sBar
      hloc_e).restrictScalars k
  let eq_res : Localization.Away (Ideal.Quotient.mk mC gC) ≃ₐ[k] Localization.Away e :=
    (eq_q_C_CB.trans eq_q_CB_B).trans eq_B_e
  have heq_y :
      eq_res (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
        (Ideal.Quotient.mk mC yC)) =
        algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB (fCB yCB)) := by
    have h1 :
        eq_q_C_CB (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
          (Ideal.Quotient.mk mC yC)) =
          algebraMap (CB ⧸ mCB) (Localization.Away (Ideal.Quotient.mk mCB gB))
            (Ideal.Quotient.mk mCB yCB) := by
      dsimp only [eq_q_C_CB]
      rw [awayQuotientAlgEquivOfAlgEquiv_algebraMap, eCB.symm_apply_eq.mpr heCB_yB.symm]
    have h2 :
        eq_q_CB_B (algebraMap (CB ⧸ mCB) (Localization.Away (Ideal.Quotient.mk mCB gB))
          (Ideal.Quotient.mk mCB yCB)) =
          algebraMap A (Localization.Away (Ideal.Quotient.mk mB (fCB gB)))
            (Ideal.Quotient.mk mB (fCB yCB)) := by
      dsimp only [eq_q_CB_B]
      change Localization.awayMap fBar_CB.toRingHom (Ideal.Quotient.mk mCB gB)
          (algebraMap (CB ⧸ mCB) _ (Ideal.Quotient.mk mCB yCB)) = _
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
    have h3 :
        eq_B_e (algebraMap A (Localization.Away (Ideal.Quotient.mk mB (fCB gB)))
          (Ideal.Quotient.mk mB (fCB yCB))) =
          algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB (fCB yCB)) :=
      (awayAlgEquivOfIsUnitMul (Ideal.Quotient.mk mB (fCB gB)) e sBar hgB_bar he_unit_sBar
        hloc_e).commutes (Ideal.Quotient.mk mB (fCB yCB))
    dsimp only [eq_res]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, h2, h3]
  have heq_y_symm :
      eq_res.symm (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB (fCB yCB))) =
        algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
          (Ideal.Quotient.mk mC yC) :=
    eq_res.symm_apply_eq.mpr heq_y.symm
  have hy_C :
      aeval (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
        (Ideal.Quotient.mk mC yC)) p = 0 :=
    algEquiv_aeval_eq_zero eq_res.symm _ _ heq_y_symm p hy_e
  refine ⟨hy_C, ?_⟩
  exact algEquiv_adjoinRoot_liftAlgHom_bijective eq_res.symm _ _ heq_y_symm p hy_e hbij_p_e

private theorem exists_residually_comaximal_away_algEquiv_adjoin_step {R E : Type*}
    [CommRing R] [IsLocalRing R] [CommRing E] [Algebra R E] (B : Subalgebra R E)
    [Module.Finite R B] (s_i : B)
    (hbij_s : Function.Bijective (Localization.awayMap B.val.toRingHom s_i))
    (p : (IsLocalRing.ResidueField R)[X]) (hp_monic : p.Monic) (hp_irr : Irreducible p)
    (hp_sep : p.Separable) (hp0 : p.coeff 0 ≠ 0)
    (φ : AdjoinRoot p ≃ₐ[IsLocalRing.ResidueField R]
      Localization.Away
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) s_i)) :
    let m := IsLocalRing.maximalIdeal R
    let k := IsLocalRing.ResidueField R
    let mB := m.map (algebraMap R B)
    let A := B ⧸ mB
    ∃ (t_i : E) (e_i : A) (y_i : E) (G_i : R[X]) (p_i : k[X]),
      (∃ b_i : B, (b_i : E) = t_i ∧
        Ideal.Quotient.mk mB b_i = e_i ^ 2 * Ideal.Quotient.mk mB s_i) ∧
      IsUnit (algebraMap A (Localization.Away (Ideal.Quotient.mk mB s_i)) e_i) ∧
      let C := Algebra.adjoin R ({y_i} : Set E)
      let mC := m.map (algebraMap R C)
      let g : C := ⟨aeval y_i G_i, aeval_mem_adjoin_singleton R y_i⟩
      let yC : C := ⟨y_i, Algebra.self_mem_adjoin_singleton R y_i⟩
      Module.Finite R C ∧
      p_i.Monic ∧ Irreducible p_i ∧ p_i.Separable ∧ p_i.coeff 0 ≠ 0 ∧
      Nonempty (Localization.Away g ≃ₐ[R] Localization.Away t_i) ∧
      ∃ hy : aeval (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
        (Ideal.Quotient.mk mC yC)) p_i = 0,
        Function.Bijective (AdjoinRoot.liftAlgHom p_i
          (Algebra.ofId k (Localization.Away (Ideal.Quotient.mk mC g)))
          (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
            (Ideal.Quotient.mk mC yC))
          (by
            change p_i.eval₂ (algebraMap k _) _ = 0
            rw [← Polynomial.aeval_def]
            exact hy)) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let mB := m.map (algebraMap R B)
  let A := B ⧸ mB
  have hAfin : Module.Finite k A := Module.Finite.of_restrictScalars_finite R k A
  let sBar : A := Ideal.Quotient.mk mB s_i
  obtain ⟨u, N, _, he_idem, ⟨hloc_e⟩⟩ :=
    exists_idempotent_away_equiv_of_finite (k := k) (A := A) sBar
  let e : A := (sBar * u) ^ N
  obtain ⟨yB, eLift, heLift_mk, hmod, hy_e, hbij_p_e⟩ :=
    exists_adjoin_generator_lift_of_idempotent_away_algEquiv s_i e he_idem hloc_e p hp0 φ
  obtain ⟨pDet, r, hr_pos, hpDet_mem, hpDet_mk, hpDet_bij⟩ :=
    exists_determinant_mul_adjoin_mem yB eLift hmod
  have hpDet_e : Ideal.Quotient.mk mB (pDet : B) = e := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    rw [hpDet_mk, heLift_mk, he_idem.pow_succ_eq]
  let CB := Algebra.adjoin R ({yB} : Set B)
  let w : CB := ⟨(pDet : B) * s_i, hpDet_mem s_i⟩
  let gB : CB := pDet * w
  let gB_val : B := gB
  have hgB_mem : gB_val ∈ Algebra.adjoin R ({yB} : Set B) := gB.2
  rw [Algebra.adjoin_singleton_eq_range_aeval R yB] at hgB_mem
  obtain ⟨G, hG⟩ := hgB_mem
  let y : E := (yB : E)
  let C := Algebra.adjoin R ({y} : Set E)
  let t_i : E := ((gB : B) : E)
  let gC : C := ⟨aeval y G, aeval_mem_adjoin_singleton R y⟩
  let yC : C := ⟨y, Algebra.self_mem_adjoin_singleton R y⟩
  let yCB : CB := ⟨yB, Algebra.self_mem_adjoin_singleton R yB⟩
  have heq_map : CB.map B.val = C := by
    change (Algebra.adjoin R ({yB} : Set B)).map B.val = Algebra.adjoin R ({(yB : E)} : Set E)
    rw [AlgHom.map_adjoin_singleton]
    rfl
  let eCB : CB ≃ₐ[R] C :=
    (Subalgebra.equivMapOfInjective CB B.val Subtype.val_injective).trans
      (Subalgebra.equivOfEq (CB.map B.val) C heq_map)
  have hG_E : aeval y G = t_i := by
    have h1 : ((aeval yB G : B) : E) = aeval (yB : E) G :=
      (aeval_algHom_apply B.val yB G).symm
    have hG' : aeval yB G = (gB : B) := hG
    rw [← h1, hG']
  have heCB_gB : eCB gB = gC := by
    apply Subtype.val_injective
    change ((gB : B) : E) = aeval y G
    exact hG_E.symm
  have heCB_yB : eCB yCB = yC := Subtype.val_injective rfl
  have hCfin : Module.Finite R C := by
    have hyB_int : IsIntegral R yB := Algebra.IsIntegral.isIntegral yB
    have hy_int : IsIntegral R y := IsIntegral.map B.val hyB_int
    exact Algebra.finite_adjoin_simple_of_isIntegral hy_int
  have hbij_gB_B : Function.Bijective (Localization.awayMap CB.val.toRingHom gB) :=
    Localization.awayMap_bijective_of_dvd CB.val.toRingHom (dvd_mul_right pDet w) hpDet_bij
  let gB_elem : B := (gB : B)
  have hdvd_s_gB : s_i ∣ gB_elem :=
    ⟨pDet * pDet, by
      change (pDet : B) * ((pDet : B) * s_i) = s_i * ((pDet : B) * (pDet : B))
      rw [mul_comm s_i _, mul_assoc]⟩
  have hbij_gB_E : Function.Bijective (Localization.awayMap B.val.toRingHom gB_elem) :=
    Localization.awayMap_bijective_of_dvd B.val.toRingHom hdvd_s_gB hbij_s
  let eq_C_CB : Localization.Away gC ≃ₐ[R] Localization.Away gB :=
    algEquivAwayOfAlgEquivEq eCB.symm gC gB (eCB.symm_apply_eq.mpr heCB_gB.symm)
  let eq_CB_B : Localization.Away gB ≃ₐ[R] Localization.Away gB_elem :=
    AlgEquiv.ofBijective (Localization.awayMapₐ CB.val gB) hbij_gB_B
  let eq_B_E : Localization.Away gB_elem ≃ₐ[R] Localization.Away t_i :=
    AlgEquiv.ofBijective (Localization.awayMapₐ B.val gB_elem) hbij_gB_E
  let eq_C_E : Localization.Away gC ≃ₐ[R] Localization.Away t_i :=
    (eq_C_CB.trans eq_CB_B).trans eq_B_E
  have he_unit_sBar : IsUnit (algebraMap A (Localization.Away sBar) e) := by
    rw [← hloc_e.commutes e]
    exact (IsLocalization.Away.algebraMap_isUnit e).map hloc_e.toRingHom
  have hgB_bar : Ideal.Quotient.mk mB gB_elem = e ^ 2 * sBar := by
    change Ideal.Quotient.mk mB ((pDet : B) * ((pDet : B) * s_i)) = e ^ 2 * sBar
    rw [map_mul, map_mul, hpDet_e, ← mul_assoc, ← sq]
  obtain ⟨hy_C, hbij_C⟩ :=
    exists_residually_comaximal_away_algEquiv_adjoin_res CB.val eCB yCB gB yC gC yB gB_elem
      heCB_gB heCB_yB rfl rfl hbij_gB_B p e sBar hgB_bar he_unit_sBar hloc_e hy_e hbij_p_e
  exact ⟨t_i, e, y, G, p, ⟨gB_elem, rfl, hgB_bar⟩, he_unit_sBar, hCfin, hp_monic, hp_irr,
    hp_sep, hp0, ⟨eq_C_E⟩, hy_C, hbij_C⟩

/-- Local reduction over a local ring `(R, m)`: for a finite-type formally unramified
`R`-algebra `E`, there exist `t : Fin n → E` comaximal modulo `mE` such that each `E[1 / t i]` is
isomorphic to `R[y][1 / G(y)]` with `R[y]` finite over `R` and `(R[y] / m R[y])[1 / G(y)]`
isomorphic over `k` to `AdjoinRoot p` for a monic, irreducible, separable polynomial `p` with
nonzero constant term. -/
theorem exists_residually_comaximal_away_algEquiv_adjoin {R E : Type*} [CommRing R] [IsLocalRing R]
    [CommRing E] [Algebra R E] [Algebra.FiniteType R E] [Algebra.FormallyUnramified R E] :
    ∃ (n : ℕ) (t : Fin n → E),
      Ideal.span (Set.range fun i =>
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R E)) (t i)) = ⊤ ∧
      ∀ i, ∃ (y : E) (G : R[X]) (p : (IsLocalRing.ResidueField R)[X]),
        let C := Algebra.adjoin R ({y} : Set E)
        let mC := (IsLocalRing.maximalIdeal R).map (algebraMap R C)
        let g : C := ⟨aeval y G, aeval_mem_adjoin_singleton R y⟩
        let yC : C := ⟨y, Algebra.self_mem_adjoin_singleton R y⟩
        Module.Finite R C ∧
        p.Monic ∧ Irreducible p ∧ p.Separable ∧ p.coeff 0 ≠ 0 ∧
        Nonempty (Localization.Away g ≃ₐ[R] Localization.Away (t i)) ∧
        ∃ hy : aeval (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
          (Ideal.Quotient.mk mC yC)) p = 0,
          Function.Bijective (AdjoinRoot.liftAlgHom p
            (Algebra.ofId (IsLocalRing.ResidueField R)
              (Localization.Away (Ideal.Quotient.mk mC g)))
            (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
              (Ideal.Quotient.mk mC yC))
            (by simpa [Polynomial.aeval_def] using hy)) := by
  classical
  obtain ⟨B, n, s, hBfin, hspan_s, hres⟩ :=
    exists_finite_subalgebra_residue_field_splitting (R := R) (E := E)
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let mB := m.map (algebraMap R B)
  let mE := m.map (algebraMap R E)
  let A := B ⧸ mB
  have hstep : ∀ i : Fin n, ∃ (t_i : E) (e_i : A) (y_i : E) (G_i : R[X]) (p_i : k[X]),
      (∃ b_i : B, (b_i : E) = t_i ∧
        Ideal.Quotient.mk mB b_i = e_i ^ 2 * Ideal.Quotient.mk mB (s i)) ∧
      IsUnit (algebraMap A (Localization.Away (Ideal.Quotient.mk mB (s i))) e_i) ∧
      let C := Algebra.adjoin R ({y_i} : Set E)
      let mC := m.map (algebraMap R C)
      let g : C := ⟨aeval y_i G_i, aeval_mem_adjoin_singleton R y_i⟩
      let yC : C := ⟨y_i, Algebra.self_mem_adjoin_singleton R y_i⟩
      Module.Finite R C ∧
      p_i.Monic ∧ Irreducible p_i ∧ p_i.Separable ∧ p_i.coeff 0 ≠ 0 ∧
      Nonempty (Localization.Away g ≃ₐ[R] Localization.Away t_i) ∧
      ∃ hy : aeval (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
        (Ideal.Quotient.mk mC yC)) p_i = 0,
        Function.Bijective (AdjoinRoot.liftAlgHom p_i
          (Algebra.ofId k (Localization.Away (Ideal.Quotient.mk mC g)))
          (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC g))
            (Ideal.Quotient.mk mC yC))
          (by simpa [Polynomial.aeval_def] using hy)) := by
    intro i
    obtain ⟨hbij_s, p, hp_monic, hp_irr, hp_sep, hp0, ⟨φ⟩⟩ := hres i
    exact exists_residually_comaximal_away_algEquiv_adjoin_step B (s i) hbij_s p hp_monic hp_irr
      hp_sep hp0 φ
  choose t e y G p h_b h_unit h_fin h_mon h_irr h_sep h_c0 h_eq h_hy h_bij using hstep
  refine ⟨n, t, ?_, fun i => ⟨y i, G i, p i, h_fin i, h_mon i, h_irr i, h_sep i, h_c0 i,
    h_eq i, h_hy i, h_bij i⟩⟩
  by_contra hne
  obtain ⟨Q, hQmax, hQle⟩ := Ideal.exists_le_maximal _ hne
  let Ebar := E ⧸ mE
  have hnot_all : ¬ ∀ i : Fin n, Ideal.Quotient.mk mE (s i : E) ∈ Q := by
    intro hall
    apply hQmax.ne_top
    rw [eq_top_iff, ← hspan_s, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hall i
  push Not at hnot_all
  obtain ⟨i, hiQ⟩ := hnot_all
  have hdisj : Disjoint (Submonoid.powers (Ideal.Quotient.mk mE (s i : E)) : Set Ebar) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, rfl⟩ hmem
    exact hiQ (hQmax.isPrime.mem_of_pow_mem r hmem)
  let Ei := Localization.Away (Ideal.Quotient.mk mE (s i : E))
  let Qloc : Ideal Ei := Q.map (algebraMap Ebar Ei)
  have hQloc_ne : Qloc ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint _ _ _).mpr hdisj
  have hmBE : mB ≤ mE.comap B.val.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    simp [mE]
  let fBar : A →ₐ[k] Ebar :=
    { __ := Ideal.quotientMap mE B.val.toRingHom hmBE
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
        rfl }
  let ψ : Localization.Away (Ideal.Quotient.mk mB (s i)) →ₐ[k] Ei :=
    Localization.awayMapₐ fBar (Ideal.Quotient.mk mB (s i))
  obtain ⟨b_i, hb_i_E, hb_i_mk⟩ := h_b i
  have ht_mem : Ideal.Quotient.mk mE (t i) ∈ Q :=
    hQle (Ideal.subset_span ⟨i, rfl⟩)
  have ht_loc : algebraMap Ebar Ei (Ideal.Quotient.mk mE (t i)) ∈ Qloc :=
    Ideal.mem_map_of_mem _ ht_mem
  have hEq :
      algebraMap Ebar Ei (Ideal.Quotient.mk mE (t i)) =
        ψ (algebraMap A _ (e i)) ^ 2 *
          algebraMap Ebar Ei (Ideal.Quotient.mk mE (s i : E)) := by
    have h_b_img :
        ψ (algebraMap A _ (Ideal.Quotient.mk mB b_i)) =
          algebraMap Ebar Ei (Ideal.Quotient.mk mE (b_i : E)) :=
      IsLocalization.map_eq
        (T := Submonoid.powers (fBar.toRingHom (Ideal.Quotient.mk mB (s i))))
        (Q := Localization.Away (fBar.toRingHom (Ideal.Quotient.mk mB (s i))))
        (g := fBar.toRingHom) (Submonoid.powers_le.mpr (Submonoid.mem_powers _))
        (Ideal.Quotient.mk mB b_i)
    have h_s_img :
        ψ (algebraMap A _ (Ideal.Quotient.mk mB (s i))) =
          algebraMap Ebar Ei (Ideal.Quotient.mk mE (s i : E)) :=
      IsLocalization.map_eq
        (T := Submonoid.powers (fBar.toRingHom (Ideal.Quotient.mk mB (s i))))
        (Q := Localization.Away (fBar.toRingHom (Ideal.Quotient.mk mB (s i))))
        (g := fBar.toRingHom) (Submonoid.powers_le.mpr (Submonoid.mem_powers _))
        (Ideal.Quotient.mk mB (s i))
    rw [← hb_i_E, ← h_b_img, hb_i_mk, map_mul, map_pow, map_mul, map_pow, h_s_img]
  have hunit_t : IsUnit (algebraMap Ebar Ei (Ideal.Quotient.mk mE (t i))) := by
    rw [hEq]
    exact (((h_unit i).map ψ.toRingHom).pow 2).mul (IsLocalization.Away.algebraMap_isUnit _)
  exact hQloc_ne (Qloc.eq_top_of_isUnit_mem ht_loc hunit_t)

/-! ### Section 4: Monic degree stabilization and candidate presentation surjection -/

private lemma aeval_map_residue_quotient {R A : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] (y : A) (Q : R[X]) :
    let mA := (IsLocalRing.maximalIdeal R).map (algebraMap R A)
    aeval (Ideal.Quotient.mk mA y) (Q.map (IsLocalRing.residue R)) =
      Ideal.Quotient.mk mA (aeval y Q) := by
  intro mA
  rw [← Ideal.Quotient.mkₐ_eq_mk R mA, ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk]
  change aeval (Ideal.Quotient.mk mA y) (Q.map (algebraMap R (IsLocalRing.ResidueField R))) =
    aeval (Ideal.Quotient.mk mA y) Q
  rw [aeval_map_algebraMap]

private lemma exists_monic_dvd_residue_pow_mul_aux {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] [Module.Finite R C] (y : C)
    (hy : Algebra.adjoin R ({y} : Set C) = ⊤) (G : R[X])
    (p : (IsLocalRing.ResidueField R)[X]) (n : ℕ)
    (hvan : (G.map (IsLocalRing.residue R)).aeval
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) y) ^ n *
        p.aeval (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) y) = 0) :
    ∀ d : ℕ, ∀ Q₀ : R[X], Q₀.natDegree ≤ d → Q₀.Monic → aeval y Q₀ = 0 →
      ∃ Q : R[X], Q.Monic ∧ aeval y Q = 0 ∧
        Q.map (IsLocalRing.residue R) ∣ G.map (IsLocalRing.residue R) ^ n * p := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let res := IsLocalRing.residue R
  let mC := m.map (algebraMap R C)
  let A := C ⧸ mC
  let yBar : A := Ideal.Quotient.mk mC y
  let f : k[X] := G.map res ^ n * p
  have hf_van : aeval yBar f = 0 := by
    simpa [f, map_mul, map_pow] using hvan
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q₀ hd Q₀_monic hQ₀y
    let Q₀Bar : k[X] := Q₀.map res
    have hQ₀Bar_monic : Q₀Bar.Monic := Q₀_monic.map res
    have hQ₀Bar_ne : Q₀Bar ≠ 0 := hQ₀Bar_monic.ne_zero
    have hQ₀Bar_deg : Q₀Bar.natDegree = Q₀.natDegree := Q₀_monic.natDegree_map res
    have hQ₀Bar_van : aeval yBar Q₀Bar = 0 := by
      rw [show aeval yBar Q₀Bar = Ideal.Quotient.mk mC (aeval y Q₀) from
        aeval_map_residue_quotient y Q₀, hQ₀y, map_zero]
    let P : k[X] := EuclideanDomain.gcd Q₀Bar f
    have hP_dvd_Q : P ∣ Q₀Bar := EuclideanDomain.gcd_dvd_left Q₀Bar f
    have hP_dvd_f : P ∣ f := EuclideanDomain.gcd_dvd_right Q₀Bar f
    have hP_ne : P ≠ 0 := fun h0 => hQ₀Bar_ne (by simpa [h0] using hP_dvd_Q)
    have hP_van : aeval yBar P = 0 := by
      have hbez : P = Q₀Bar * EuclideanDomain.gcdA Q₀Bar f +
          f * EuclideanDomain.gcdB Q₀Bar f :=
        EuclideanDomain.gcd_eq_gcd_ab Q₀Bar f
      rw [hbez, map_add, map_mul, map_mul, hQ₀Bar_van, hf_van, zero_mul, zero_mul, add_zero]
    have hP_deg_le : P.natDegree ≤ Q₀.natDegree := by
      rw [← hQ₀Bar_deg]
      exact Polynomial.natDegree_le_of_dvd hP_dvd_Q hQ₀Bar_ne
    by_cases hdeg_eq : P.natDegree = Q₀.natDegree
    · refine ⟨Q₀, Q₀_monic, hQ₀y, ?_⟩
      obtain ⟨h, hh⟩ := hP_dvd_Q
      have hh_ne : h ≠ 0 := fun h0 => hQ₀Bar_ne (by simp [hh, h0])
      have hh_deg : h.natDegree = 0 := by
        have hsum : Q₀Bar.natDegree = P.natDegree + h.natDegree := by
          rw [hh, Polynomial.natDegree_mul hP_ne hh_ne]
        omega
      have hunit_h : IsUnit h := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg]
        refine Polynomial.isUnit_C.mpr ?_
        exact Ne.isUnit fun h0 => hh_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg, h0,
          map_zero])
      exact dvd_trans (hunit_h.dvd_mul_right.mp (hh ▸ dvd_rfl)) hP_dvd_f
    · have hlt : P.natDegree < Q₀.natDegree := lt_of_le_of_ne hP_deg_le hdeg_eq
      let d₁ : ℕ := P.natDegree
      let P₁ : k[X] := Polynomial.C P.leadingCoeff⁻¹ * P
      have hP_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have hP₁_monic : P₁.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hP_lc]
      have hP₁_deg : P₁.natDegree = d₁ := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hP_lc)]
      have hP₁_van : aeval yBar P₁ = 0 := by
        simp [P₁, hP_van]
      let N : Submodule R C := Submodule.span R (Set.range fun j : Fin d₁ => y ^ (j : ℕ))
      have hN_top : (⊤ : Submodule R C) ≤ N := by
        refine Submodule.le_of_le_smul_of_le_jacobson
          (Module.finite_def.mp inferInstance)
          (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
        intro c _
        have hc_adj : c ∈ Algebra.adjoin R ({y} : Set C) := by
          rw [hy]
          trivial
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hc_adj
        obtain ⟨H, hH⟩ := hc_adj
        let r : k[X] := H.map res %ₘ P₁
        have hr_eval : aeval yBar r = Ideal.Quotient.mk mC c := by
          have hdiv := (Polynomial.modByMonic_add_div (H.map res) P₁).symm
          have hHc : Ideal.Quotient.mk mC c = aeval yBar (H.map res) := by
            rw [← hH]
            exact (aeval_map_residue_quotient y H).symm
          rw [hHc]
          conv_rhs => rw [hdiv]
          simp [r, hP₁_van]
        have hr_deg : ∀ j : ℕ, d₁ ≤ j → r.coeff j = 0 := by
          intro j hj
          by_cases hd₁ : d₁ = 0
          · have hP₁_one : P₁ = 1 :=
              Polynomial.eq_one_of_monic_natDegree_zero hP₁_monic (hP₁_deg.trans hd₁)
            have hr0 : r = 0 := by simp [r, hP₁_one]
            simp [hr0]
          · have hP₁_ne_one : P₁ ≠ 1 := fun h1 => hd₁ (by simpa [h1] using hP₁_deg.symm)
            have hr_lt : r.natDegree < P₁.natDegree :=
              Polynomial.natDegree_modByMonic_lt (H.map res) hP₁_monic hP₁_ne_one
            rw [hP₁_deg] at hr_lt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr_lt hj)
        have hr_sum : r = ∑ j : Fin d₁, Polynomial.C (r.coeff j) * X ^ (j : ℕ) := by
          ext j
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          by_cases hj : j < d₁
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro l _ hl
              have hne : j ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
              rw [ite_eq_right_iff]
              exact fun h => False.elim (hne h)
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          · have hjge : d₁ ≤ j := Nat.le_of_not_lt hj
            rw [hr_deg j hjge, Finset.sum_eq_zero]
            intro l _
            have hne : j ≠ (l : ℕ) := Nat.ne_of_gt (lt_of_lt_of_le l.isLt hjge)
            rw [ite_eq_right_iff]
            exact fun h => False.elim (hne h)
        choose a_R ha_R using fun j : Fin d₁ => IsLocalRing.residue_surjective (r.coeff j)
        let n₀ : C := ∑ j : Fin d₁, a_R j • y ^ (j : ℕ)
        have hn₀_mem : n₀ ∈ N :=
          N.sum_mem fun j _ => N.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        have hdiff_mem : c - n₀ ∈ m • (⊤ : Submodule R C) := by
          rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
            ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          have hn₀_bar : Ideal.Quotient.mk mC n₀ = aeval yBar r := by
            conv_rhs => rw [hr_sum]
            simp only [n₀, map_sum, map_mul, aeval_X_pow]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ha_R j, Algebra.smul_def, map_mul, map_pow, aeval_C]
            change algebraMap R A (a_R j) * yBar ^ (j : ℕ) =
              algebraMap k A (res (a_R j)) * yBar ^ (j : ℕ)
            rw [IsScalarTower.algebraMap_apply R k A]
            rfl
          rw [hn₀_bar, hr_eval]
        exact Submodule.mem_sup.mpr ⟨n₀, hn₀_mem, c - n₀, hdiff_mem, add_sub_cancel n₀ c⟩
      have hyd_mem : y ^ d₁ ∈ N := hN_top trivial
      obtain ⟨c_R, hc_R⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hyd_mem
      let tail : R[X] := ∑ j : Fin d₁, Polynomial.C (c_R j) * X ^ (j : ℕ)
      let Q₁ : R[X] := X ^ d₁ - tail
      have htail_deg : tail.degree < d₁ := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d₁)).mpr
        intro j _
        refine (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (c_R j)).trans_lt ?_
        exact Nat.cast_lt.mpr j.isLt
      have hQ₁_monic : Q₁.Monic := Polynomial.monic_X_pow_sub htail_deg
      have hQ₁_deg : Q₁.natDegree = d₁ := by
        have hdeg_eq' : Q₁.degree = (X ^ d₁ : R[X]).degree :=
          Polynomial.degree_sub_eq_left_of_degree_lt (by simpa using htail_deg)
        have hnat : Q₁.natDegree = (X ^ d₁ : R[X]).natDegree :=
          Polynomial.natDegree_eq_of_degree_eq hdeg_eq'
        simpa using hnat
      have hQ₁_aeval : aeval y Q₁ = 0 := by
        simp only [Q₁, tail, map_sub, map_pow, aeval_X, map_sum, map_mul]
        rw [sub_eq_zero]
        refine hc_R.symm.trans ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, aeval_C]
      exact ih d₁ (lt_of_lt_of_le hlt hd) Q₁ hQ₁_deg.le hQ₁_monic hQ₁_aeval

/-- Monic degree stabilization: given a finite monogenic `R`-algebra `C = R[y]` over a local ring
`(R, m)` and `G : R[X]`, `p : k[X]` with `Ḡ(ȳ)^n p(ȳ) = 0` in `C / mC`, there exists a monic
polynomial `Q : R[X]` with `Q(y) = 0` in `C` such that `Q̄ ∣ Ḡ^n p` in `k[X]`. -/
theorem exists_monic_dvd_residue_pow_mul {R C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing C] [Algebra R C] [Module.Finite R C] (y : C)
    (hy : Algebra.adjoin R ({y} : Set C) = ⊤) (G : R[X])
    (p : (IsLocalRing.ResidueField R)[X]) (n : ℕ)
    (hvan : (G.map (IsLocalRing.residue R)).aeval
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) y) ^ n *
        p.aeval (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R C)) y) = 0) :
    ∃ Q : R[X], Q.Monic ∧ aeval y Q = 0 ∧
      Q.map (IsLocalRing.residue R) ∣ G.map (IsLocalRing.residue R) ^ n * p := by
  obtain ⟨Q₀, hQ₀_monic, hQ₀_aeval⟩ := Algebra.IsIntegral.isIntegral (R := R) y
  exact exists_monic_dvd_residue_pow_mul_aux y hy G p n hvan Q₀.natDegree Q₀ le_rfl hQ₀_monic
    (by simpa [Polynomial.aeval_def] using hQ₀_aeval)

private noncomputable def candidateSurjection₀ {R C : Type*} [CommRing R] [CommRing C]
    [Algebra R C] (y : C) (Q G : R[X]) (hQy : aeval y Q = 0) :
    AdjoinRoot Q →ₐ[R] Localization.Away (aeval y G) :=
  let v : AdjoinRoot Q →ₐ[R] C :=
    AdjoinRoot.liftAlgHom Q (Algebra.ofId R C) y <| by
      change Q.eval₂ (algebraMap R C) y = 0
      rw [← Polynomial.aeval_def]
      exact hQy
  (IsScalarTower.toAlgHom R C (Localization.Away (aeval y G))).comp v

/-- Canonical `R`-algebra homomorphism `(R[X] / (Q))[1 / G] →ₐ[R] C[1 / G(y)]` sending
`AdjoinRoot.root Q` to the image of `y`. -/
noncomputable def candidateSurjection {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    (y : C) (Q G : R[X]) (hQy : aeval y Q = 0) :
    Localization.Away (AdjoinRoot.mk Q G) →ₐ[R] Localization.Away (aeval y G) :=
  IsLocalization.Away.liftAlgHom (AdjoinRoot.mk Q G) (f := candidateSurjection₀ y Q G hQy) <| by
    have hfv : candidateSurjection₀ y Q G hQy (AdjoinRoot.mk Q G) =
        algebraMap C (Localization.Away (aeval y G)) (aeval y G) := by
      rw [candidateSurjection₀, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        AdjoinRoot.liftAlgHom_mk]
      change algebraMap C _ (G.eval₂ (algebraMap R C) y) = _
      rw [← Polynomial.aeval_def]
    rw [hfv]
    exact IsLocalization.Away.algebraMap_isUnit (aeval y G)

/-- Evaluating `candidateSurjection` on the image of `H : R[X]` in `(R[X] / (Q))[1 / G]`
gives the image of `aeval y H` in `C[1 / G(y)]`. -/
@[simp]
theorem candidateSurjection_algebraMap_mk {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    (y : C) (Q G : R[X]) (hQy : aeval y Q = 0) (H : R[X]) :
    candidateSurjection y Q G hQy
      (algebraMap (AdjoinRoot Q) (Localization.Away (AdjoinRoot.mk Q G))
        (AdjoinRoot.mk Q H)) =
      algebraMap C (Localization.Away (aeval y G)) (aeval y H) := by
  rw [candidateSurjection, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    candidateSurjection₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    IsScalarTower.coe_toAlgHom', AdjoinRoot.liftAlgHom_mk]
  change algebraMap C _ (H.eval₂ (algebraMap R C) y) = _
  rw [← Polynomial.aeval_def]

/-- Evaluating `candidateSurjection` on `AdjoinRoot.root Q` gives the image of `y`. -/
@[simp]
theorem candidateSurjection_algebraMap_root {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    (y : C) (Q G : R[X]) (hQy : aeval y Q = 0) :
    candidateSurjection y Q G hQy
      (algebraMap (AdjoinRoot Q) (Localization.Away (AdjoinRoot.mk Q G))
        (AdjoinRoot.root Q)) =
      algebraMap C (Localization.Away (aeval y G)) y := by
  rw [← AdjoinRoot.mk_X, candidateSurjection_algebraMap_mk, aeval_X]

/-- For `Q` dividing `G^n p` modulo `m`, `candidateSurjection` is surjective and induces a
bijection modulo `m` whenever `AdjoinRoot p` maps bijectively onto the residue algebra of
`C[1 / G(y)]`. -/
theorem candidateSurjection_surjective_and_residue_bijective {R C : Type*} [CommRing R]
    [IsLocalRing R] [CommRing C] [Algebra R C] (y : C)
    (hy : Algebra.adjoin R ({y} : Set C) = ⊤) (Q G : R[X]) (hQy : aeval y Q = 0)
    (p : (IsLocalRing.ResidueField R)[X]) (n : ℕ)
    (hp_dvd : Q.map (IsLocalRing.residue R) ∣ G.map (IsLocalRing.residue R) ^ n * p)
    (hy_root :
      let E' := Localization.Away (aeval y G)
      let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
      let yBar : E' ⧸ mE' := Ideal.Quotient.mk mE' (algebraMap C E' y)
      aeval yBar p = 0)
    (hbij :
      let E' := Localization.Away (aeval y G)
      let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
      let yBar : E' ⧸ mE' := Ideal.Quotient.mk mE' (algebraMap C E' y)
      Function.Bijective (AdjoinRoot.liftAlgHom p
        (Algebra.ofId (IsLocalRing.ResidueField R) (E' ⧸ mE')) yBar
        (by
          change p.eval₂ (algebraMap (IsLocalRing.ResidueField R) (E' ⧸ mE')) yBar = 0
          rw [← Polynomial.aeval_def]
          exact hy_root))) :
    let S := Localization.Away (AdjoinRoot.mk Q G)
    let E' := Localization.Away (aeval y G)
    let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
    let u := candidateSurjection y Q G hQy
    Function.Surjective u ∧
      Function.Bijective (Ideal.quotientMap (I := mS) mE' u.toRingHom (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
        simp [mE'])) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let res := IsLocalRing.residue R
  let S := Localization.Away (AdjoinRoot.mk Q G)
  let E' := Localization.Away (aeval y G)
  let mS := m.map (algebraMap R S)
  let mE' := m.map (algebraMap R E')
  let u := candidateSurjection y Q G hQy
  have hv_surj : Function.Surjective
      (AdjoinRoot.liftAlgHom Q (Algebra.ofId R C) y <| by
        change Q.eval₂ (algebraMap R C) y = 0
        rw [← Polynomial.aeval_def]
        exact hQy) := by
    intro c
    have hc : c ∈ Algebra.adjoin R ({y} : Set C) := by
      rw [hy]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨H, rfl⟩ := hc
    exact ⟨AdjoinRoot.mk Q H, by simp [Polynomial.aeval_def]⟩
  have hu_surj : Function.Surjective u := by
    intro z
    obtain ⟨k₀, c, hc⟩ := IsLocalization.Away.surj (aeval y G) z
    obtain ⟨w, hw⟩ := hv_surj c
    let invS : S := IsLocalization.Away.invSelf (AdjoinRoot.mk Q G)
    refine ⟨algebraMap (AdjoinRoot Q) S w * invS ^ k₀, ?_⟩
    obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective w
    have hHw : aeval y H = c := by simpa [Polynomial.aeval_def] using hw
    have hu_inv : u invS * algebraMap C E' (aeval y G) = 1 := by
      rw [← candidateSurjection_algebraMap_mk y Q G hQy G, ← map_mul]
      have hmul : invS * algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G) = 1 :=
        (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf (AdjoinRoot.mk Q G))
      rw [hmul, map_one]
    have hmul_pow :
        u (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q H) * invS ^ k₀) *
          algebraMap C E' (aeval y G) ^ k₀ =
          algebraMap C E' c := by
      rw [map_mul, map_pow, candidateSurjection_algebraMap_mk, hHw, mul_assoc, ← mul_pow,
        hu_inv, one_pow, mul_one]
    exact ((IsLocalization.Away.algebraMap_isUnit (aeval y G)).pow k₀).mul_right_cancel
      (hmul_pow.trans hc.symm)
  refine ⟨hu_surj, ?_⟩
  let uBar : S ⧸ mS →ₐ[k] E' ⧸ mE' := quotientMaximalIdealMap u
  let a : S := algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q)
  let aBar : S ⧸ mS := Ideal.Quotient.mk mS a
  have ha_Q : aeval a Q = 0 := by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have haBar_Q : aeval aBar (Q.map res) = 0 := by
    rw [show aeval aBar (Q.map res) = Ideal.Quotient.mk mS (aeval a Q) from
      aeval_map_residue_quotient a Q, ha_Q, map_zero]
  have haBar_G :
      aeval aBar (G.map res) =
        Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) := by
    rw [show aeval aBar (G.map res) = Ideal.Quotient.mk mS (aeval a G) from
      aeval_map_residue_quotient a G, aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
  have hunit_G : IsUnit (aeval aBar (G.map res)) := by
    rw [haBar_G]
    exact (IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk Q G)).map (Ideal.Quotient.mk mS)
  have haBar_p : aeval aBar p = 0 := by
    obtain ⟨K, hK⟩ := hp_dvd
    have hmul : aeval aBar (G.map res) ^ n * aeval aBar p = 0 := by
      rw [← map_pow, ← map_mul, show G.map res ^ n * p =
        Q.map res * K from hK, map_mul, haBar_Q, zero_mul]
    exact (hunit_G.pow n).mul_right_eq_zero.mp hmul
  let ψ : AdjoinRoot p →ₐ[k] S ⧸ mS :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId k (S ⧸ mS)) aBar <| by
      change p.eval₂ (algebraMap k (S ⧸ mS)) aBar = 0
      rw [← Polynomial.aeval_def]
      exact haBar_p
  let yBar : E' ⧸ mE' := Ideal.Quotient.mk mE' (algebraMap C E' y)
  let liftE' : AdjoinRoot p →ₐ[k] E' ⧸ mE' :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId k (E' ⧸ mE')) yBar <| by
      change p.eval₂ (algebraMap k (E' ⧸ mE')) yBar = 0
      rw [← Polynomial.aeval_def]
      exact hy_root
  have hcomp : uBar.comp ψ = liftE' := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, ψ, liftE', AdjoinRoot.liftAlgHom_root]
    change Ideal.Quotient.mk mE' (u a) = yBar
    rw [show u a = algebraMap C E' y from candidateSurjection_algebraMap_root y Q G hQy]
  let Φ : AdjoinRoot p ≃ₐ[k] E' ⧸ mE' := AlgEquiv.ofBijective liftE' hbij
  have hunit_mkG : IsUnit (AdjoinRoot.mk p (G.map res)) := by
    have hΦG : Φ (AdjoinRoot.mk p (G.map res)) =
        Ideal.Quotient.mk mE' (algebraMap C E' (aeval y G)) := by
      change liftE' (AdjoinRoot.mk p (G.map res)) = _
      rw [AdjoinRoot.liftAlgHom_mk]
      change aeval yBar (G.map res) = _
      have h1 : aeval yBar (G.map res) =
          Ideal.Quotient.mk mE' (aeval (algebraMap C E' y) G) :=
        aeval_map_residue_quotient (algebraMap C E' y) G
      have h2 : aeval (algebraMap C E' y) G = algebraMap C E' (aeval y G) := by
        rw [← IsScalarTower.coe_toAlgHom' R C E', aeval_algHom_apply]
      rw [h1, h2]
    have hunit_img : IsUnit (Φ (AdjoinRoot.mk p (G.map res))) := by
      rw [hΦG]
      exact (IsLocalization.Away.algebraMap_isUnit (aeval y G)).map (Ideal.Quotient.mk mE')
    simpa using hunit_img.map Φ.symm.toRingHom
  obtain ⟨invG_unit, hinvG_eq⟩ := hunit_mkG
  let invG : AdjoinRoot p := (invG_unit⁻¹ : (AdjoinRoot p)ˣ)
  have hinvG_mul : invG * AdjoinRoot.mk p (G.map res) = 1 := by
    rw [← hinvG_eq]
    exact invG_unit.inv_mul
  have hψ_surj : Function.Surjective ψ := by
    intro zBar
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zBar
    obtain ⟨k₀, w, hw⟩ := IsLocalization.Away.surj (AdjoinRoot.mk Q G) z
    obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective w
    refine ⟨AdjoinRoot.mk p (H.map res) * invG ^ k₀, ?_⟩
    have hψ_G :
        ψ (AdjoinRoot.mk p (G.map res)) =
          Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) := by
      change aeval aBar (G.map res) = _
      exact haBar_G
    have hψ_H :
        ψ (AdjoinRoot.mk p (H.map res)) =
          Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q H)) := by
      change aeval aBar (H.map res) = _
      rw [show aeval aBar (H.map res) = Ideal.Quotient.mk mS (aeval a H) from
        aeval_map_residue_quotient a H, aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
    have hψ_inv :
        ψ invG * Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) = 1 := by
      rw [← hψ_G, ← map_mul, hinvG_mul, map_one]
    have hw_bar :
        Ideal.Quotient.mk mS z *
          Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) ^ k₀ =
          Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q H)) := by
      rw [← map_pow, ← map_mul, hw]
    have hpow_bar :
        ψ (AdjoinRoot.mk p (H.map res) * invG ^ k₀) *
          Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) ^ k₀ =
          Ideal.Quotient.mk mS (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q H)) := by
      rw [map_mul, map_pow, hψ_H, mul_assoc, ← mul_pow, hψ_inv, one_pow, mul_one]
    exact (hunit_G.pow k₀).mul_right_cancel (by
      rw [haBar_G]
      exact hpow_bar.trans hw_bar.symm)
  have hψ_inj : Function.Injective ψ := by
    have hcomp_inj : Function.Injective (uBar.comp ψ) := by
      rw [hcomp]
      exact hbij.1
    exact Function.Injective.of_comp hcomp_inj
  let eψ : AdjoinRoot p ≃ₐ[k] S ⧸ mS := AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  have huBar_eq : (uBar : S ⧸ mS → E' ⧸ mE') = Φ ∘ eψ.symm := by
    ext x
    calc
      uBar x = uBar (eψ (eψ.symm x)) := by rw [eψ.apply_symm_apply]
      _ = (uBar.comp ψ) (eψ.symm x) := rfl
      _ = Φ (eψ.symm x) := by rw [hcomp]; rfl
  change Function.Bijective (uBar : S ⧸ mS → E' ⧸ mE')
  rw [huBar_eq]
  exact Φ.bijective.comp eψ.symm.bijective

/-- Candidate standard étale surjection for finite-type formally unramified algebras over a
local ring `(R, m)`: there exist `t : Fin n → E` comaximal modulo `mE`, monic polynomials
`Q : R[X]`, `G : R[X]`, and surjective `R`-algebra homomorphisms
`(R[X] / (Q))[1 / G] →ₐ[R] E[1 / t i]` inducing bijections modulo `m`. -/
theorem exists_candidate_surjection_of_unramified {R E : Type*} [CommRing R] [IsLocalRing R]
    [CommRing E] [Algebra R E] [Algebra.FiniteType R E] [Algebra.FormallyUnramified R E] :
    ∃ (n : ℕ) (t : Fin n → E),
      Ideal.span (Set.range fun i =>
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R E)) (t i)) = ⊤ ∧
      ∀ i : Fin n, ∃ (Q G : R[X])
        (u : Localization.Away (AdjoinRoot.mk Q G) →ₐ[R] Localization.Away (t i)),
        Q.Monic ∧ Function.Surjective u ∧
        let mS := (IsLocalRing.maximalIdeal R).map
          (algebraMap R (Localization.Away (AdjoinRoot.mk Q G)))
        let mE := (IsLocalRing.maximalIdeal R).map
          (algebraMap R (Localization.Away (t i)))
        Function.Bijective (Ideal.quotientMap (I := mS) mE u.toRingHom (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
          simp [mE])) := by
  classical
  obtain ⟨n, t, hspan_t, hdata⟩ :=
    exists_residually_comaximal_away_algEquiv_adjoin (R := R) (E := E)
  refine ⟨n, t, hspan_t, fun i => ?_⟩
  obtain ⟨y, G, p, hCfin, hp_monic, hp_irr, hp_sep, hp0, ⟨eLoc⟩, hy_C, hbij_C⟩ := hdata i
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let res := IsLocalRing.residue R
  let C := Algebra.adjoin R ({y} : Set E)
  let mC := m.map (algebraMap R C)
  let gC : C := ⟨aeval y G, aeval_mem_adjoin_singleton R y⟩
  let yC : C := ⟨y, Algebra.self_mem_adjoin_singleton R y⟩
  have hgC_eq : aeval yC G = gC := by
    apply Subtype.val_injective
    exact (aeval_algHom_apply C.val yC G).symm
  have hyC_top : Algebra.adjoin R ({yC} : Set C) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : E) ∈ Algebra.adjoin R ({y} : Set E) := x.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
    obtain ⟨H, hH⟩ := hx
    refine ⟨H, Subtype.val_injective ?_⟩
    change (aeval yC H : E) = (x : E)
    rw [← hH]
    exact (aeval_algHom_apply C.val yC H).symm
  have hvan_loc :
      algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
        (aeval (Ideal.Quotient.mk mC yC) p) = 0 := by
    have h1 :
        algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
          (aeval (Ideal.Quotient.mk mC yC) p) =
          aeval (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
            (Ideal.Quotient.mk mC yC)) p :=
      (aeval_algHom_apply
        (IsScalarTower.toAlgHom k (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC)))
        (Ideal.Quotient.mk mC yC) p).symm
    rw [h1, hy_C]
  have hvan_eq :
      algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC))
          (aeval (Ideal.Quotient.mk mC yC) p) =
        algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC gC)) 0 :=
    hvan_loc.trans (map_zero _).symm
  obtain ⟨n₀, hn₀⟩ := IsLocalization.Away.exists_of_eq (Ideal.Quotient.mk mC gC) hvan_eq
  rw [mul_zero] at hn₀
  have hgBar_eq :
      Ideal.Quotient.mk mC gC = (G.map res).aeval (Ideal.Quotient.mk mC yC) := by
    rw [← hgC_eq]
    exact (aeval_map_residue_quotient yC G).symm
  have hvan :
      (G.map res).aeval (Ideal.Quotient.mk mC yC) ^ n₀ * p.aeval (Ideal.Quotient.mk mC yC) = 0 := by
    rw [← hgBar_eq]
    exact hn₀
  obtain ⟨Q, hQ_monic, hQyC, hp_dvd⟩ :=
    exists_monic_dvd_residue_pow_mul yC hyC_top G p n₀ hvan
  let E' := Localization.Away (aeval yC G)
  let mE' := m.map (algebraMap R E')
  let yBarE' : E' ⧸ mE' := Ideal.Quotient.mk mE' (algebraMap C E' yC)
  obtain ⟨eLoc'⟩ : Nonempty (Localization.Away (aeval yC G) ≃ₐ[R] Localization.Away (t i)) := by
    rw [hgC_eq]
    exact ⟨eLoc⟩
  obtain ⟨hy_C', hbij_C'⟩ :
      ∃ hy' : aeval (algebraMap (C ⧸ mC)
          (Localization.Away (Ideal.Quotient.mk mC (aeval yC G))) (Ideal.Quotient.mk mC yC)) p = 0,
        Function.Bijective (AdjoinRoot.liftAlgHom p
          (Algebra.ofId k (Localization.Away (Ideal.Quotient.mk mC (aeval yC G))))
          (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC (aeval yC G)))
            (Ideal.Quotient.mk mC yC))
          (by
            change p.eval₂ (algebraMap k _) _ = 0
            rw [← Polynomial.aeval_def]
            exact hy')) := by
    rw [hgC_eq]
    exact ⟨hy_C, hbij_C⟩
  let q_C_E' :
      Localization.Away (Ideal.Quotient.mk mC (aeval yC G)) ≃ₐ[k] (E' ⧸ mE') :=
    quotientLocalizationAwayEquiv (R := R) (aeval yC G)
  have hq_y :
      q_C_E' (algebraMap (C ⧸ mC) (Localization.Away (Ideal.Quotient.mk mC (aeval yC G)))
        (Ideal.Quotient.mk mC yC)) = yBarE' :=
    quotientLocalizationAwayEquiv_algebraMap (aeval yC G) yC
  have hy_root' : aeval yBarE' p = 0 :=
    algEquiv_aeval_eq_zero q_C_E' _ yBarE' hq_y p hy_C'
  have hbij' :
      Function.Bijective (AdjoinRoot.liftAlgHom p (Algebra.ofId k (E' ⧸ mE')) yBarE'
        (by
          change p.eval₂ (algebraMap k _) _ = 0
          rw [← Polynomial.aeval_def]
          exact hy_root')) :=
    algEquiv_adjoinRoot_liftAlgHom_bijective q_C_E' _ yBarE' hq_y p hy_C' hbij_C'
  obtain ⟨hu₀_surj, hu₀_bar_bij⟩ :=
    candidateSurjection_surjective_and_residue_bijective yC hyC_top Q G hQyC p n₀ hp_dvd
      hy_root' hbij'
  let u₀ := candidateSurjection yC Q G hQyC
  let u : Localization.Away (AdjoinRoot.mk Q G) →ₐ[R] Localization.Away (t i) :=
    eLoc'.toAlgHom.comp u₀
  refine ⟨Q, G, u, hQ_monic, eLoc'.surjective.comp hu₀_surj, ?_⟩
  exact bijective_quotientMap_comp_algEquiv u₀ eLoc' _ hu₀_bar_bij

end Papers.arxiv_2601_04143

