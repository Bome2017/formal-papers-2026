module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Local structure of étale
   algebra", arXiv:2601.04143v1, https://arxiv.org/abs/2601.04143v1. Original paper copyright (c)
   2026 Thierry Coquand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04143.LocalStructure
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal

/-!
# Global Structure of Étale Algebras and Raynaud's Flatness Deduction

This module formalizes the first half of Section 6 of Thierry Coquand's "Local structure of étale
algebra" (`arXiv:2601.04143v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04143.exists_notMem_isStandardEtale_localizationAway_tensorProduct`:
  Spreads out a standard étale presentation of `R_p ⊗[R] B` (with `B` finitely presented over `R`)
  to `R_f ⊗[R] B` for some `f ∉ p`.
* `Papers.arxiv_2601_04143.global_standardEtale_of_local_atPrime`:
  Patches local standard étale presentations over `Spec E` to a finite affine cover of `E`
  dominated by comaximal principal open subsets of `Spec R`.
* `Papers.arxiv_2601_04143.global_structure_etale_away`:
  Theorem 2 (lines 149–152 of `zmt3.tex`): for any étale `R`-algebra `E`, there exist comaximal
  `s₁, ..., sₘ ∈ E` and `f₁, ..., fₘ ∈ R` (comaximal in `E`) such that each `E[1 / sᵢ]` is
  standard étale over `R[1 / fᵢ]`.
* `Papers.arxiv_2601_04143.flat_of_isStandardEtale` and
  `Papers.arxiv_2601_04143.flat_of_etale_via_global_structure`:
  Raynaud's deduction of flatness for étale algebras from Theorem 2 (line 160 of `zmt3.tex`).

## Source correspondence

* Section 6 (lines 144–158 of `zmt3.tex`):
  `exists_notMem_isStandardEtale_localizationAway_tensorProduct`,
  `global_standardEtale_of_local_atPrime`, and `global_structure_etale_away` (Theorem 2).
* Section 6 (line 160 of `zmt3.tex`):
  `flat_of_isStandardEtale` and `flat_of_etale_via_global_structure`.
-/

public section

namespace Papers.arxiv_2601_04143

open Polynomial
open scoped TensorProduct

universe u v

/-! ### Spreading out from `Localization.AtPrime p` to `Localization.Away f` -/

section SpreadingOut

private noncomputable def toAtPrime {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (f : R) (hf : f ∉ p) : Localization.Away f →ₐ[R] Localization.AtPrime p :=
  IsLocalization.Away.liftAlgHom f (f := Algebra.ofId R (Localization.AtPrime p))
    (IsLocalization.map_units (Localization.AtPrime p) (⟨f, hf⟩ : p.primeCompl))

private noncomputable def awayToAway {R : Type*} [CommRing R] {f f' : R} (hdvd : f ∣ f') :
    Localization.Away f →ₐ[R] Localization.Away f' :=
  IsLocalization.Away.liftAlgHom f (f := Algebra.ofId R (Localization.Away f'))
    (IsLocalization.Away.isUnit_of_dvd f' hdvd)

private lemma toAtPrime_comp_awayToAway {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {f f' : R} (hdvd : f ∣ f') (hf : f ∉ p) (hf' : f' ∉ p) :
    (toAtPrime p f' hf').comp (awayToAway hdvd) = toAtPrime p f hf := by
  ext

private lemma toAtPrime_ringHom_comp {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {f f' : R} (hdvd : f ∣ f') (hf : f ∉ p) (hf' : f' ∉ p) :
    (toAtPrime p f' hf').toRingHom.comp (awayToAway hdvd).toRingHom =
      (toAtPrime p f hf).toRingHom :=
  congrArg AlgHom.toRingHom (toAtPrime_comp_awayToAway p hdvd hf hf')

private lemma awayToAway_comp {R : Type*} [CommRing R] {f₁ f₂ f₃ : R}
    (h₁₂ : f₁ ∣ f₂) (h₂₃ : f₂ ∣ f₃) :
    (awayToAway h₂₃).comp (awayToAway h₁₂) = awayToAway (h₁₂.trans h₂₃) := by
  ext

private lemma awayToAway_ringHom_comp {R : Type*} [CommRing R] {f₁ f₂ f₃ : R}
    (h₁₂ : f₁ ∣ f₂) (h₂₃ : f₂ ∣ f₃) :
    (awayToAway h₂₃).toRingHom.comp (awayToAway h₁₂).toRingHom =
      (awayToAway (h₁₂.trans h₂₃)).toRingHom :=
  congrArg AlgHom.toRingHom (awayToAway_comp h₁₂ h₂₃)

private lemma poly_map_toAtPrime_away {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {f f' : R} (hdvd : f ∣ f') (hf : f ∉ p) (hf' : f' ∉ p)
    (q : (Localization.Away f)[X]) :
    (q.map (awayToAway hdvd).toRingHom).map (toAtPrime p f' hf').toRingHom =
      q.map (toAtPrime p f hf).toRingHom := by
  rw [Polynomial.map_map, toAtPrime_ringHom_comp p hdvd hf hf']

private noncomputable def tensorToAtPrime {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (p : Ideal R) [p.IsPrime] (f : R) (hf : f ∉ p) :
    Localization.Away f ⊗[R] B →ₐ[R] Localization.AtPrime p ⊗[R] B :=
  Algebra.TensorProduct.map (toAtPrime p f hf) (AlgHom.id R B)

private noncomputable def tensorAwayToAway {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {f f' : R} (hdvd : f ∣ f') :
    Localization.Away f ⊗[R] B →ₐ[R] Localization.Away f' ⊗[R] B :=
  Algebra.TensorProduct.map (awayToAway hdvd) (AlgHom.id R B)

private lemma tensorToAtPrime_comp_tensorAwayToAway {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (p : Ideal R) [p.IsPrime] {f f' : R} (hdvd : f ∣ f')
    (hf : f ∉ p) (hf' : f' ∉ p) :
    (tensorToAtPrime (B := B) p f' hf').comp (tensorAwayToAway hdvd) = tensorToAtPrime p f hf := by
  apply Algebra.TensorProduct.ext <;> ext; simp [tensorToAtPrime, tensorAwayToAway]

private lemma tensorAwayToAway_comp {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {f₁ f₂ f₃ : R} (h₁₂ : f₁ ∣ f₂) (h₂₃ : f₂ ∣ f₃) :
    (tensorAwayToAway (B := B) h₂₃).comp (tensorAwayToAway h₁₂) =
      tensorAwayToAway (h₁₂.trans h₂₃) := by
  apply Algebra.TensorProduct.ext <;> ext; simp [tensorAwayToAway]

private lemma tensorMap_aeval {R B C D : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (θ : C →ₐ[R] D)
    (x : C ⊗[R] B) (q : C[X]) :
    Algebra.TensorProduct.map θ (AlgHom.id R B) (aeval x q) =
      aeval (Algebra.TensorProduct.map θ (AlgHom.id R B) x) (q.map θ.toRingHom) := by
  let Φ := Algebra.TensorProduct.map θ (AlgHom.id R B)
  have hcomp : Φ.toRingHom.comp (algebraMap C (C ⊗[R] B)) =
      (algebraMap D (D ⊗[R] B)).comp θ.toRingHom := by
    ext c; simp [Φ, Algebra.TensorProduct.algebraMap_apply]
  change Φ.toRingHom (aeval x q) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map,
    ← Polynomial.aeval_def]
  rfl

private lemma tensorToAtPrime_aeval {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (p : Ideal R) [p.IsPrime] (f : R) (hf : f ∉ p) (x : Localization.Away f ⊗[R] B)
    (q : (Localization.Away f)[X]) :
    tensorToAtPrime p f hf (aeval x q) =
      aeval (tensorToAtPrime p f hf x) (q.map (toAtPrime p f hf).toRingHom) :=
  tensorMap_aeval (toAtPrime p f hf) x q

private lemma hasMap_tensorMap {R B C D : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (θ : C →ₐ[R] D)
    {P : StandardEtalePair C} {P_D : StandardEtalePair D}
    (hf : P.f.map θ.toRingHom = P_D.f) (hg : P.g.map θ.toRingHom = P_D.g)
    {x : C ⊗[R] B} (hx : P.HasMap x) :
    P_D.HasMap (Algebra.TensorProduct.map θ (AlgHom.id R B) x) := by
  refine ⟨?_, ?_⟩
  · rw [← hf, ← tensorMap_aeval, hx.1, map_zero]
  · rw [← hg, ← tensorMap_aeval]
    exact hx.2.map _

private lemma hasMap_tensorAwayToAway {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {f f' : R} (hdvd : f ∣ f') (P : StandardEtalePair (Localization.Away f))
    {x : Localization.Away f ⊗[R] B} (hx : P.HasMap x) :
    (P.map (awayToAway hdvd).toRingHom).HasMap (tensorAwayToAway hdvd x) :=
  hasMap_tensorMap (awayToAway hdvd) (StandardEtalePair.map_f _ _).symm
    (StandardEtalePair.map_g _ _).symm hx

private lemma one_tmul_algebraMap_mul {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (r : R) (x : B) :
    (1 : A) ⊗ₜ[R] (algebraMap R B r * x) =
      ((1 : A) ⊗ₜ[R] x) * (algebraMap R A r ⊗ₜ[R] (1 : B)) := by
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private lemma exists_notMem_lift_atPrime_finite {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (f : R) (hf : f ∉ p) {ι : Type*} [Finite ι] (y : ι → Localization.AtPrime p) :
    ∃ (f' : R) (hf' : f' ∉ p), f ∣ f' ∧ ∃ y' : ι → Localization.Away f',
      ∀ i, toAtPrime p f' hf' (y' i) = y i := by
  classical
  cases nonempty_fintype ι
  have hmk : ∀ i : ι, ∃ (r : R) (s : p.primeCompl),
      IsLocalization.mk' (Localization.AtPrime p) r s = y i :=
    fun i => IsLocalization.exists_mk'_eq p.primeCompl (y i)
  choose r s hs using hmk
  let f' : R := f * ∏ i : ι, (s i).1
  have hf' : f' ∉ p := p.primeCompl.mul_mem hf (p.primeCompl.prod_mem fun i _ => (s i).2)
  have hs_unit : ∀ i : ι, IsUnit (algebraMap R (Localization.Away f') (s i).1) := fun i =>
    IsLocalization.Away.isUnit_of_dvd f'
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) f)
  let y' : ι → Localization.Away f' := fun i =>
    algebraMap R (Localization.Away f') (r i) * ↑((hs_unit i).unit⁻¹)
  refine ⟨f', hf', dvd_mul_right f _, y', fun i => ?_⟩
  apply (IsLocalization.map_units (Localization.AtPrime p) (s i)).mul_right_cancel
  calc
    toAtPrime p f' hf' (y' i) * algebraMap R (Localization.AtPrime p) (s i).1
        = toAtPrime p f' hf' (y' i * algebraMap R (Localization.Away f') (s i).1) := by
          rw [← (toAtPrime p f' hf').commutes (s i).1, ← map_mul]
    _ = toAtPrime p f' hf' (algebraMap R (Localization.Away f') (r i)) := by
          dsimp only [y']; rw [mul_assoc, (hs_unit i).val_inv_mul, mul_one]
    _ = algebraMap R (Localization.AtPrime p) (r i) := (toAtPrime p f' hf').commutes (r i)
    _ = y i * algebraMap R (Localization.AtPrime p) (s i).1 := by
          rw [← hs i, IsLocalization.mk'_spec]

private lemma exists_notMem_lift_poly_finite {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (f : R) (hf : f ∉ p) {ι : Type*} [Finite ι] (Q : ι → (Localization.AtPrime p)[X]) :
    ∃ (f' : R) (hf' : f' ∉ p), f ∣ f' ∧ ∃ Q' : ι → (Localization.Away f')[X],
      ∀ i, (Q' i).map (toAtPrime p f' hf').toRingHom = Q i := by
  classical
  let idx := Σ i : ι, ↑(Q i).support
  have : Finite idx := Finite.instSigma
  obtain ⟨f', hf', hdvd, c, hc⟩ := exists_notMem_lift_atPrime_finite p f hf
    (fun (ik : idx) => (Q ik.1).coeff ik.2.1)
  refine ⟨f', hf', hdvd, fun i => ∑ k ∈ (Q i).support.attach, C (c ⟨i, k⟩) * X ^ k.1, fun i => ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (Q i)]
  rw [← Finset.sum_attach (Q i).support]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc ⟨i, k⟩]

private lemma exists_notMem_lift_monic_poly {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (f : R) (hf : f ∉ p) (Q : (Localization.AtPrime p)[X]) (hQ : Q.Monic) :
    ∃ (f' : R) (hf' : f' ∉ p), f ∣ f' ∧ ∃ Q' : (Localization.Away f')[X],
      Q'.Monic ∧ Q'.map (toAtPrime p f' hf').toRingHom = Q := by
  classical
  obtain ⟨f', hf', hdvd, c, hc⟩ := exists_notMem_lift_atPrime_finite p f hf
    (fun k : Fin Q.natDegree => Q.coeff k.1)
  let Q' : (Localization.Away f')[X] :=
    X ^ Q.natDegree + ∑ k : Fin Q.natDegree, C (c k) * X ^ (k : ℕ)
  refine ⟨f', hf', hdvd, Q', Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c), ?_⟩
  have hmap : Q'.map (toAtPrime p f' hf').toRingHom =
      X ^ Q.natDegree + ∑ k : Fin Q.natDegree, C (Q.coeff k.1) * X ^ (k : ℕ) := by
    simp only [Q', Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc k]
  rw [hmap]
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy n Q.natDegree with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, zero_add, Finset.sum_eq_single ⟨n, hlt⟩]
    · simp
    · intro k _ hk; exact ite_eq_right (fun h : n = ↑k => hk (Fin.ext h.symm))
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_left rfl, hQ.coeff_natDegree, Finset.sum_eq_zero, add_zero]
    intro k _; exact ite_eq_right (Ne.symm k.isLt.ne)
  · rw [ite_eq_right hgt.ne', zero_add, Finset.sum_eq_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    intro k _; exact ite_eq_right (k.isLt.trans hgt).ne'

private lemma exists_notMem_eq_away_finite {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (f : R) (hf : f ∉ p) {ι : Type*} [Finite ι] (a b : ι → Localization.Away f)
    (hab : ∀ i, toAtPrime p f hf (a i) = toAtPrime p f hf (b i)) :
    ∃ (f' : R) (hdvd : f ∣ f'), f' ∉ p ∧ ∀ i, awayToAway hdvd (a i) = awayToAway hdvd (b i) := by
  classical
  cases nonempty_fintype ι
  have hwit : ∀ i : ι, ∃ c ∈ p.primeCompl, ∃ k₁ k₂ r₁ r₂,
      a i * algebraMap R (Localization.Away f) f ^ k₁ = algebraMap R (Localization.Away f) r₁ ∧
      b i * algebraMap R (Localization.Away f) f ^ k₂ = algebraMap R (Localization.Away f) r₂ ∧
      c * (f ^ k₂ * r₁) = c * (f ^ k₁ * r₂) := by
    intro i
    obtain ⟨k₁, r₁, hr₁⟩ := IsLocalization.Away.surj f (a i)
    obtain ⟨k₂, r₂, hr₂⟩ := IsLocalization.Away.surj f (b i)
    have hRp : algebraMap R (Localization.AtPrime p) (f ^ k₂ * r₁) =
        algebraMap R (Localization.AtPrime p) (f ^ k₁ * r₂) := by
      have ha : toAtPrime p f hf (a i) * algebraMap R (Localization.AtPrime p) f ^ k₁ =
          algebraMap R (Localization.AtPrime p) r₁ := by
        rw [← (toAtPrime p f hf).commutes, ← map_pow, ← map_mul, hr₁, AlgHom.commutes]
      have hb : toAtPrime p f hf (b i) * algebraMap R (Localization.AtPrime p) f ^ k₂ =
          algebraMap R (Localization.AtPrime p) r₂ := by
        rw [← (toAtPrime p f hf).commutes, ← map_pow, ← map_mul, hr₂, AlgHom.commutes]
      rw [map_mul, map_pow, ← ha, hab i, mul_left_comm, ← mul_assoc, hb, map_mul, map_pow,
        mul_comm]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).mp hRp
    exact ⟨c.1, c.2, k₁, k₂, r₁, r₂, hr₁, hr₂, hc⟩
  choose c hc k₁ k₂ r₁ r₂ hr₁ hr₂ heq using hwit
  let f' : R := f * ∏ i : ι, c i
  have hf' : f' ∉ p := p.primeCompl.mul_mem hf (p.primeCompl.prod_mem fun i _ => hc i)
  refine ⟨f', dvd_mul_right f _, hf', fun i => ?_⟩
  have hf_u : IsUnit (algebraMap R (Localization.Away f') f) :=
    IsLocalization.Away.isUnit_of_dvd f' (dvd_mul_right f _)
  have hci_u : IsUnit (algebraMap R (Localization.Away f') (c i)) :=
    IsLocalization.Away.isUnit_of_dvd f'
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) f)
  apply (hci_u.mul (hf_u.pow (k₁ i + k₂ i))).mul_right_cancel
  have hdvd : f ∣ f' := dvd_mul_right f _
  have ha' : awayToAway hdvd (a i) * algebraMap R (Localization.Away f') f ^ k₁ i =
      algebraMap R (Localization.Away f') (r₁ i) := by
    rw [← (awayToAway hdvd).commutes, ← map_pow, ← map_mul, hr₁ i, AlgHom.commutes]
  have hb' : awayToAway hdvd (b i) * algebraMap R (Localization.Away f') f ^ k₂ i =
      algebraMap R (Localization.Away f') (r₂ i) := by
    rw [← (awayToAway hdvd).commutes, ← map_pow, ← map_mul, hr₂ i, AlgHom.commutes]
  calc
    awayToAway hdvd (a i) * (algebraMap R _ (c i) * algebraMap R _ f ^ (k₁ i + k₂ i))
        = (awayToAway hdvd (a i) * algebraMap R _ f ^ k₁ i) *
            (algebraMap R _ (c i) * algebraMap R _ f ^ k₂ i) := by rw [pow_add]; ring
    _ = algebraMap R _ (c i * (f ^ k₂ i * r₁ i)) := by
          rw [ha', map_mul, map_mul, map_pow]; ring
    _ = algebraMap R _ (c i * (f ^ k₁ i * r₂ i)) := by rw [heq i]
    _ = (awayToAway hdvd (b i) * algebraMap R _ f ^ k₂ i) *
            (algebraMap R _ (c i) * algebraMap R _ f ^ k₁ i) := by
          rw [hb', map_mul, map_mul, map_pow]; ring
    _ = awayToAway hdvd (b i) * (algebraMap R _ (c i) * algebraMap R _ f ^ (k₁ i + k₂ i)) := by
          rw [pow_add]; ring

private lemma exists_notMem_eq_poly_away_finite {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (f : R) (hf : f ∉ p) {ι : Type*} [Finite ι] (P Q : ι → (Localization.Away f)[X])
    (hPQ : ∀ i, (P i).map (toAtPrime p f hf).toRingHom = (Q i).map (toAtPrime p f hf).toRingHom) :
    ∃ (f' : R) (hdvd : f ∣ f'), f' ∉ p ∧ ∀ i,
      (P i).map (awayToAway hdvd).toRingHom = (Q i).map (awayToAway hdvd).toRingHom := by
  classical
  let idx := Σ i : ι, ↑((P i).support ∪ (Q i).support)
  have : Finite idx := Finite.instSigma
  obtain ⟨f', hdvd, hf', heq⟩ := exists_notMem_eq_away_finite p f hf
    (fun (ik : idx) => (P ik.1).coeff ik.2.1) (fun (ik : idx) => (Q ik.1).coeff ik.2.1)
    (fun ik => by
      have h := congrArg (fun q : (Localization.AtPrime p)[X] => q.coeff ik.2.1) (hPQ ik.1)
      simpa [Polynomial.coeff_map] using h)
  refine ⟨f', hdvd, hf', fun i => ?_⟩
  ext k
  simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  by_cases hk : k ∈ (P i).support ∪ (Q i).support
  · exact heq ⟨i, ⟨k, hk⟩⟩
  · simp only [Finset.mem_union, Polynomial.mem_support_iff, not_or, not_not] at hk
    rw [hk.1, hk.2]

private lemma exists_notMem_lift_tensor_atPrime_finite {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (p : Ideal R) [p.IsPrime] (f : R) (hf : f ∉ p) {ι : Type*} [Finite ι]
    (z : ι → Localization.AtPrime p ⊗[R] B) :
    ∃ (f' : R) (hf' : f' ∉ p), f ∣ f' ∧ ∃ z' : ι → Localization.Away f' ⊗[R] B,
      ∀ i, tensorToAtPrime (B := B) p f' hf' (z' i) = z i := by
  classical
  cases nonempty_fintype ι
  have hsurj : ∀ i : ι, ∃ (b : B) (c : R) (hc : c ∉ p),
      z i * (algebraMap R (Localization.AtPrime p) c ⊗ₜ[R] (1 : B)) = (1 : _) ⊗ₜ[R] b := by
    let := Algebra.TensorProduct.rightAlgebra (R := R) (A := Localization.AtPrime p) (B := B)
    have : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl)
        (Localization.AtPrime p ⊗[R] B) :=
      IsLocalization.tensorRight (Localization.AtPrime p) p.primeCompl
    intro i
    obtain ⟨⟨b, ⟨_, c, hc, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid B p.primeCompl) (z i)
    refine ⟨b, c, hc, ?_⟩
    have h1 : algebraMap B (Localization.AtPrime p ⊗[R] B) (algebraMap R B c) =
        algebraMap R (Localization.AtPrime p) c ⊗ₜ[R] (1 : B) := by
      rw [Algebra.TensorProduct.right_algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply',
        Algebra.TensorProduct.algebraMap_apply]
    have h2 : algebraMap B (Localization.AtPrime p ⊗[R] B) b = (1 : _) ⊗ₜ[R] b := rfl
    rwa [h1, h2] at hz
  choose b c hc hz using hsurj
  let f' : R := f * ∏ i : ι, c i
  have hf' : f' ∉ p := p.primeCompl.mul_mem hf (p.primeCompl.prod_mem fun i _ => hc i)
  have hc_unit : ∀ i : ι, IsUnit (algebraMap R (Localization.Away f') (c i)) := fun i =>
    IsLocalization.Away.isUnit_of_dvd f'
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) f)
  let z' : ι → Localization.Away f' ⊗[R] B := fun i =>
    (↑((hc_unit i).unit⁻¹) : Localization.Away f') ⊗ₜ[R] b i
  refine ⟨f', hf', dvd_mul_right f _, z', fun i => ?_⟩
  have hunit_Rp : IsUnit (algebraMap R (Localization.AtPrime p) (c i) ⊗ₜ[R] (1 : B)) :=
    (IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨c i, hc i⟩).map
      (Algebra.TensorProduct.includeLeftRingHom : Localization.AtPrime p →+* _)
  apply hunit_Rp.mul_right_cancel
  calc
    tensorToAtPrime p f' hf' (z' i) *
        (algebraMap R (Localization.AtPrime p) (c i) ⊗ₜ[R] (1 : B))
        = (toAtPrime p f' hf' ↑((hc_unit i).unit⁻¹) *
            algebraMap R (Localization.AtPrime p) (c i)) ⊗ₜ[R] b i := by
          simp [z', tensorToAtPrime, Algebra.TensorProduct.tmul_mul_tmul]
    _ = toAtPrime p f' hf'
          (↑((hc_unit i).unit⁻¹) * algebraMap R (Localization.Away f') (c i)) ⊗ₜ[R] b i := by
          rw [map_mul, AlgHom.commutes]
    _ = (1 : Localization.AtPrime p) ⊗ₜ[R] b i := by simp
    _ = z i * (algebraMap R (Localization.AtPrime p) (c i) ⊗ₜ[R] (1 : B)) := (hz i).symm

private lemma exists_notMem_eq_tensor_away_finite {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (p : Ideal R) [p.IsPrime] (f : R) (hf : f ∉ p) {ι : Type*} [Finite ι]
    (a b : ι → Localization.Away f ⊗[R] B)
    (hab : ∀ i, tensorToAtPrime (B := B) p f hf (a i) = tensorToAtPrime (B := B) p f hf (b i)) :
    ∃ (f' : R) (hdvd : f ∣ f'), f' ∉ p ∧ ∀ i,
      tensorAwayToAway hdvd (a i) = tensorAwayToAway hdvd (b i) := by
  classical
  cases nonempty_fintype ι
  have hwit : ∀ i : ι, ∃ (c : R) (hc : c ∉ p) (k₁ k₂ : ℕ) (x₁ x₂ : B),
      a i * ((algebraMap R (Localization.Away f) f ^ k₁) ⊗ₜ[R] (1 : B)) =
        (1 : Localization.Away f) ⊗ₜ[R] x₁ ∧
      b i * ((algebraMap R (Localization.Away f) f ^ k₂) ⊗ₜ[R] (1 : B)) =
        (1 : Localization.Away f) ⊗ₜ[R] x₂ ∧
      algebraMap R B c * (algebraMap R B f ^ k₂ * x₁) =
        algebraMap R B c * (algebraMap R B f ^ k₁ * x₂) := by
    intro i
    have hsurj : ∀ z : Localization.Away f ⊗[R] B, ∃ (k : ℕ) (x : B),
        z * ((algebraMap R (Localization.Away f) f ^ k) ⊗ₜ[R] (1 : B)) =
          (1 : Localization.Away f) ⊗ₜ[R] x := by
      let := Algebra.TensorProduct.rightAlgebra (R := R) (A := Localization.Away f) (B := B)
      have : IsLocalization.Away (algebraMap R B f) (Localization.Away f ⊗[R] B) :=
        IsLocalization.Away.tensorRight f (Localization.Away f)
      intro z
      obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (algebraMap R B f) z
      refine ⟨k, x, ?_⟩
      have h1 : algebraMap B (Localization.Away f ⊗[R] B) (algebraMap R B f) ^ k =
          (algebraMap R (Localization.Away f) f ^ k) ⊗ₜ[R] (1 : B) := by
        rw [Algebra.TensorProduct.right_algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply',
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_pow, one_pow]
      exact h1 ▸ hx
    obtain ⟨k₁, x₁, hx₁⟩ := hsurj (a i)
    obtain ⟨k₂, x₂, hx₂⟩ := hsurj (b i)
    have hRp : (1 : Localization.AtPrime p) ⊗ₜ[R] (algebraMap R B f ^ k₂ * x₁) =
        (1 : Localization.AtPrime p) ⊗ₜ[R] (algebraMap R B f ^ k₁ * x₂) := by
      have ha' : tensorToAtPrime p f hf (a i) *
          ((algebraMap R (Localization.AtPrime p) f ^ k₁) ⊗ₜ[R] (1 : B)) =
          (1 : Localization.AtPrime p) ⊗ₜ[R] x₁ := by
        simpa [tensorToAtPrime, AlgHom.commutes] using congrArg (tensorToAtPrime p f hf) hx₁
      have hb' : tensorToAtPrime p f hf (b i) *
          ((algebraMap R (Localization.AtPrime p) f ^ k₂) ⊗ₜ[R] (1 : B)) =
          (1 : Localization.AtPrime p) ⊗ₜ[R] x₂ := by
        simpa [tensorToAtPrime, AlgHom.commutes] using congrArg (tensorToAtPrime p f hf) hx₂
      rw [← map_pow, one_tmul_algebraMap_mul (f ^ k₂) x₁, ← map_pow,
        one_tmul_algebraMap_mul (f ^ k₁) x₂, map_pow, map_pow, ← ha', ← hb']
      rw [mul_assoc, mul_comm ((algebraMap R _ f ^ k₁) ⊗ₜ[R] (1 : B)), ← mul_assoc, hab i]
    let := Algebra.TensorProduct.rightAlgebra (R := R) (A := Localization.AtPrime p) (B := B)
    have : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl)
        (Localization.AtPrime p ⊗[R] B) :=
      IsLocalization.tensorRight (Localization.AtPrime p) p.primeCompl
    obtain ⟨⟨_, c, hc, rfl⟩, hceq⟩ := IsLocalization.exists_of_eq
      (M := Algebra.algebraMapSubmonoid B p.primeCompl) (S := Localization.AtPrime p ⊗[R] B) hRp
    exact ⟨c, hc, k₁, k₂, x₁, x₂, hx₁, hx₂, hceq⟩
  choose c hc k₁ k₂ x₁ x₂ hx₁ hx₂ heq using hwit
  let f' : R := f * ∏ i : ι, c i
  have hf' : f' ∉ p := p.primeCompl.mul_mem hf (p.primeCompl.prod_mem fun i _ => hc i)
  refine ⟨f', dvd_mul_right f _, hf', fun i => ?_⟩
  have hf_u : IsUnit (algebraMap R (Localization.Away f') f ⊗ₜ[R] (1 : B)) :=
    (IsLocalization.Away.isUnit_of_dvd f' (dvd_mul_right f _)).map
      (Algebra.TensorProduct.includeLeftRingHom : Localization.Away f' →+* _)
  have hci_u : IsUnit (algebraMap R (Localization.Away f') (c i) ⊗ₜ[R] (1 : B)) :=
    (IsLocalization.Away.isUnit_of_dvd f'
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) f)).map
      (Algebra.TensorProduct.includeLeftRingHom : Localization.Away f' →+* _)
  apply (hci_u.mul (hf_u.pow (k₁ i + k₂ i))).mul_right_cancel
  have hdvd : f ∣ f' := dvd_mul_right f _
  have hpow : (algebraMap R (Localization.Away f') f ⊗ₜ[R] (1 : B)) ^ (k₁ i + k₂ i) =
      ((algebraMap R _ f ^ k₁ i) ⊗ₜ[R] (1 : B)) * ((algebraMap R _ f ^ k₂ i) ⊗ₜ[R] (1 : B)) := by
    simp [pow_add, Algebra.TensorProduct.tmul_pow]
  have ha' : tensorAwayToAway hdvd (a i) *
      ((algebraMap R (Localization.Away f') f ^ k₁ i) ⊗ₜ[R] (1 : B)) =
      (1 : Localization.Away f') ⊗ₜ[R] x₁ i := by
    simpa [tensorAwayToAway, AlgHom.commutes] using congrArg (tensorAwayToAway hdvd) (hx₁ i)
  have hb' : tensorAwayToAway hdvd (b i) *
      ((algebraMap R (Localization.Away f') f ^ k₂ i) ⊗ₜ[R] (1 : B)) =
      (1 : Localization.Away f') ⊗ₜ[R] x₂ i := by
    simpa [tensorAwayToAway, AlgHom.commutes] using congrArg (tensorAwayToAway hdvd) (hx₂ i)
  calc
    tensorAwayToAway hdvd (a i) *
        ((algebraMap R _ (c i) ⊗ₜ[R] (1 : B)) *
          (algebraMap R _ f ⊗ₜ[R] (1 : B)) ^ (k₁ i + k₂ i))
        = (tensorAwayToAway hdvd (a i) * ((algebraMap R _ f ^ k₁ i) ⊗ₜ[R] (1 : B))) *
            ((algebraMap R _ f ^ k₂ i) ⊗ₜ[R] (1 : B)) *
            (algebraMap R _ (c i) ⊗ₜ[R] (1 : B)) := by rw [hpow]; ring
    _ = (1 : _) ⊗ₜ[R] (algebraMap R B (c i) * (algebraMap R B f ^ k₂ i * x₁ i)) := by
          rw [ha', ← map_pow, ← one_tmul_algebraMap_mul, map_pow, ← one_tmul_algebraMap_mul]
    _ = (1 : _) ⊗ₜ[R] (algebraMap R B (c i) * (algebraMap R B f ^ k₁ i * x₂ i)) := by rw [heq i]
    _ = (tensorAwayToAway hdvd (b i) * ((algebraMap R _ f ^ k₂ i) ⊗ₜ[R] (1 : B))) *
            ((algebraMap R _ f ^ k₁ i) ⊗ₜ[R] (1 : B)) *
            (algebraMap R _ (c i) ⊗ₜ[R] (1 : B)) := by
          rw [one_tmul_algebraMap_mul, ← map_pow, one_tmul_algebraMap_mul, map_pow, ← hb']
    _ = tensorAwayToAway hdvd (b i) *
        ((algebraMap R _ (c i) ⊗ₜ[R] (1 : B)) *
          (algebraMap R _ f ⊗ₜ[R] (1 : B)) ^ (k₁ i + k₂ i)) := by rw [hpow]; ring

private noncomputable def mapPairRingHomTo {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (hf : P.f.map θ = Q.f) (hg : P.g.map θ = Q.g) : P.Ring →+* Q.Ring :=
  let : Algebra A Q.Ring := RingHom.toAlgebra ((algebraMap C Q.Ring).comp θ)
  have hmap : P.HasMap Q.X := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, ← Polynomial.eval₂_map, hf,
        ← Polynomial.aeval_def]
      exact Q.hasMap_X.1
    · rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, ← Polynomial.eval₂_map, hg,
        ← Polynomial.aeval_def]
      exact Q.hasMap_X.2
  (P.lift Q.X hmap).toRingHom

private lemma mapPairRingHomTo_X {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (hf : P.f.map θ = Q.f) (hg : P.g.map θ = Q.g) :
    mapPairRingHomTo θ P Q hf hg P.X = Q.X := by
  let := RingHom.toAlgebra ((algebraMap C Q.Ring).comp θ)
  exact P.lift_X Q.X _

private lemma mapPairRingHomTo_algebraMap {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (hf : P.f.map θ = Q.f) (hg : P.g.map θ = Q.g) (a : A) :
    mapPairRingHomTo θ P Q hf hg (algebraMap A P.Ring a) = algebraMap C Q.Ring (θ a) := by
  let := RingHom.toAlgebra ((algebraMap C Q.Ring).comp θ)
  exact (P.lift Q.X _).commutes a

private lemma mapPairRingHomTo_aeval {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (hf : P.f.map θ = Q.f) (hg : P.g.map θ = Q.g) (q : A[X]) :
    mapPairRingHomTo θ P Q hf hg (aeval P.X q) = aeval Q.X (q.map θ) := by
  have hcomp : (mapPairRingHomTo θ P Q hf hg).comp (algebraMap A P.Ring) =
      (algebraMap C Q.Ring).comp θ := by
    ext a; exact mapPairRingHomTo_algebraMap θ P Q hf hg a
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, mapPairRingHomTo_X,
    ← Polynomial.eval₂_map, ← Polynomial.aeval_def]

private lemma mapPairRingHomTo_inv_g {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (hf : P.f.map θ = Q.f) (hg : P.g.map θ = Q.g) :
    mapPairRingHomTo θ P Q hf hg (↑P.hasMap_X.2.unit⁻¹ : P.Ring) =
      (↑Q.hasMap_X.2.unit⁻¹ : Q.Ring) := by
  apply Q.hasMap_X.2.mul_left_cancel
  calc
    aeval Q.X Q.g * mapPairRingHomTo θ P Q hf hg ↑P.hasMap_X.2.unit⁻¹
        = mapPairRingHomTo θ P Q hf hg (aeval P.X P.g * ↑P.hasMap_X.2.unit⁻¹) := by
          rw [map_mul, mapPairRingHomTo_aeval θ P Q hf hg P.g, hg]
    _ = 1 := by simp
    _ = aeval Q.X Q.g * ↑Q.hasMap_X.2.unit⁻¹ := by simp

private lemma mapPairRingHomTo_comp {A C D : Type*} [CommRing A] [CommRing C] [CommRing D]
    (θ₁ : A →+* C) (θ₂ : C →+* D) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (W : StandardEtalePair D) (hf₁ : P.f.map θ₁ = Q.f) (hg₁ : P.g.map θ₁ = Q.g)
    (hf₂ : Q.f.map θ₂ = W.f) (hg₂ : Q.g.map θ₂ = W.g) :
    (mapPairRingHomTo θ₂ Q W hf₂ hg₂).comp (mapPairRingHomTo θ₁ P Q hf₁ hg₁) =
      mapPairRingHomTo (θ₂.comp θ₁) P W
        (by rw [← Polynomial.map_map, hf₁, hf₂])
        (by rw [← Polynomial.map_map, hg₁, hg₂]) := by
  let := RingHom.toAlgebra ((algebraMap D W.Ring).comp (θ₂.comp θ₁))
  have hf₁₂ : P.f.map (θ₂.comp θ₁) = W.f := by rw [← Polynomial.map_map, hf₁, hf₂]
  have hg₁₂ : P.g.map (θ₂.comp θ₁) = W.g := by rw [← Polynomial.map_map, hg₁, hg₂]
  let f₁ : P.Ring →ₐ[A] W.Ring :=
    { toRingHom := (mapPairRingHomTo θ₂ Q W hf₂ hg₂).comp (mapPairRingHomTo θ₁ P Q hf₁ hg₁)
      commutes' := fun a => by
        change mapPairRingHomTo θ₂ Q W hf₂ hg₂
            (mapPairRingHomTo θ₁ P Q hf₁ hg₁ (algebraMap A P.Ring a)) = algebraMap A W.Ring a
        rw [mapPairRingHomTo_algebraMap, mapPairRingHomTo_algebraMap]
        rfl }
  let f₂ : P.Ring →ₐ[A] W.Ring :=
    { toRingHom := mapPairRingHomTo (θ₂.comp θ₁) P W hf₁₂ hg₁₂
      commutes' := fun a => mapPairRingHomTo_algebraMap (θ₂.comp θ₁) P W hf₁₂ hg₁₂ a }
  have heq : f₁ = f₂ := P.hom_ext (by
    change mapPairRingHomTo θ₂ Q W hf₂ hg₂ (mapPairRingHomTo θ₁ P Q hf₁ hg₁ P.X) =
      mapPairRingHomTo (θ₂.comp θ₁) P W hf₁₂ hg₁₂ P.X
    rw [mapPairRingHomTo_X, mapPairRingHomTo_X, mapPairRingHomTo_X])
  exact congrArg AlgHom.toRingHom heq

private noncomputable def mapPairHom {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) : P.Ring →+* (P.map θ).Ring :=
  mapPairRingHomTo θ P (P.map θ) (StandardEtalePair.map_f P θ).symm
    (StandardEtalePair.map_g P θ).symm

private lemma mapPairHom_algebraMap {A C : Type*} [CommRing A] [CommRing C]
    (θ : A →+* C) (P : StandardEtalePair A) (a : A) :
    mapPairHom θ P (algebraMap A P.Ring a) = algebraMap C (P.map θ).Ring (θ a) :=
  mapPairRingHomTo_algebraMap θ P (P.map θ) _ _ a

private lemma mapPairRingHomTo_congr {A C : Type*} [CommRing A] [CommRing C]
    {θ₁ θ₂ : A →+* C} (hθ : θ₁ = θ₂) (P : StandardEtalePair A) (Q : StandardEtalePair C)
    (hf₁ : P.f.map θ₁ = Q.f) (hg₁ : P.g.map θ₁ = Q.g)
    (hf₂ : P.f.map θ₂ = Q.f) (hg₂ : P.g.map θ₂ = Q.g) :
    mapPairRingHomTo θ₁ P Q hf₁ hg₁ = mapPairRingHomTo θ₂ P Q hf₂ hg₂ := by
  subst hθ; rfl

private lemma equivAwayAdjoinRoot_aeval {A : Type*} [CommRing A] (P : StandardEtalePair A)
    (r : A[X]) :
    P.equivAwayAdjoinRoot (aeval P.X r) =
      algebraMap (AdjoinRoot P.f) _ (AdjoinRoot.mk P.f r) := by
  have hX : P.equivAwayAdjoinRoot P.X = algebraMap (AdjoinRoot P.f) _ (AdjoinRoot.root P.f) := by
    rw [StandardEtalePair.equivAwayAdjoinRoot, AlgEquiv.ofAlgHom_apply]
    exact P.lift_X _ _
  rw [← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, hX,
    Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq]

private lemma exists_notMem_eq_pairRing_away_finite {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] (f : R) (hf : f ∉ p) (P_f : StandardEtalePair (Localization.Away f))
    (P_p : StandardEtalePair (Localization.AtPrime p))
    (hf_eq : P_f.f.map (toAtPrime p f hf).toRingHom = P_p.f)
    (hg_eq : P_f.g.map (toAtPrime p f hf).toRingHom = P_p.g)
    {ι : Type*} [Finite ι] (u v : ι → P_f.Ring)
    (huv : ∀ i,
      mapPairRingHomTo (toAtPrime p f hf).toRingHom P_f P_p hf_eq hg_eq (u i) =
      mapPairRingHomTo (toAtPrime p f hf).toRingHom P_f P_p hf_eq hg_eq (v i)) :
    ∃ (f' : R) (hdvd : f ∣ f'), f' ∉ p ∧
      ∀ i, mapPairHom (awayToAway hdvd).toRingHom P_f (u i) =
        mapPairHom (awayToAway hdvd).toRingHom P_f (v i) := by
  classical
  have hrep : ∀ z : P_f.Ring, ∃ (k : ℕ) (q : (Localization.Away f)[X]),
      z * aeval P_f.X P_f.g ^ k = aeval P_f.X q := by
    intro z
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (AdjoinRoot.mk P_f.f P_f.g)
      (P_f.equivAwayAdjoinRoot z)
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    refine ⟨k, q, P_f.equivAwayAdjoinRoot.injective ?_⟩
    rw [map_mul, map_pow, equivAwayAdjoinRoot_aeval, equivAwayAdjoinRoot_aeval, ha]
  have hrem : ∀ i : ι, ∃ (k m : ℕ) (q₁ q₂ : (Localization.Away f)[X]),
      u i * aeval P_f.X P_f.g ^ k = aeval P_f.X q₁ ∧
      v i * aeval P_f.X P_f.g ^ k = aeval P_f.X q₂ ∧
      ((P_f.g ^ m * q₁ - P_f.g ^ m * q₂) %ₘ P_f.f).map
        (toAtPrime p f hf).toRingHom = 0 := by
    intro i
    obtain ⟨k₁, p₁, hp₁⟩ := hrep (u i)
    obtain ⟨k₂, p₂, hp₂⟩ := hrep (v i)
    let k := k₁ + k₂; let q₁ := P_f.g ^ k₂ * p₁; let q₂ := P_f.g ^ k₁ * p₂
    have hq₁ : u i * aeval P_f.X P_f.g ^ k = aeval P_f.X q₁ := by
      rw [show k = k₁ + k₂ from rfl, pow_add, ← mul_assoc, hp₁, ← map_pow, ← map_mul, mul_comm p₁]
    have hq₂ : v i * aeval P_f.X P_f.g ^ k = aeval P_f.X q₂ := by
      rw [show k = k₁ + k₂ from rfl, add_comm k₁ k₂, pow_add, ← mul_assoc, hp₂, ← map_pow,
        ← map_mul, mul_comm p₂]
    have haeval_eq : aeval P_p.X (q₁.map (toAtPrime p f hf).toRingHom) =
        aeval P_p.X (q₂.map (toAtPrime p f hf).toRingHom) := by
      rw [← mapPairRingHomTo_aeval _ P_f P_p hf_eq hg_eq q₁,
        ← mapPairRingHomTo_aeval _ P_f P_p hf_eq hg_eq q₂, ← hq₁, ← hq₂,
        map_mul, map_mul, huv i]
    have hadj_eq :
        algebraMap (AdjoinRoot P_p.f) (Localization.Away (AdjoinRoot.mk P_p.f P_p.g))
          (AdjoinRoot.mk P_p.f (q₁.map (toAtPrime p f hf).toRingHom)) =
        algebraMap (AdjoinRoot P_p.f) (Localization.Away (AdjoinRoot.mk P_p.f P_p.g))
          (AdjoinRoot.mk P_p.f (q₂.map (toAtPrime p f hf).toRingHom)) := by
      rw [← equivAwayAdjoinRoot_aeval, ← equivAwayAdjoinRoot_aeval, haeval_eq]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (AdjoinRoot.mk P_p.f P_p.g) hadj_eq
    have hmk_zero : AdjoinRoot.mk P_p.f
        ((P_p.g ^ m * q₁.map (toAtPrime p f hf).toRingHom) -
          (P_p.g ^ m * q₂.map (toAtPrime p f hf).toRingHom)) = 0 := by
      rw [map_sub, map_mul, map_mul, map_pow, hm, sub_self]
    have hmod_zero := congrArg (AdjoinRoot.modByMonicHom P_p.monic_f) hmk_zero
    rw [AdjoinRoot.modByMonicHom_mk P_p.monic_f, map_zero] at hmod_zero
    refine ⟨k, m, q₁, q₂, hq₁, hq₂, ?_⟩
    rw [Polynomial.map_modByMonic _ P_f.monic_f, hf_eq, Polynomial.map_sub]
    simpa only [q₁, q₂, Polynomial.map_mul, Polynomial.map_pow, hg_eq] using hmod_zero
  choose k m q₁ q₂ hq₁ hq₂ hmod_zero using hrem
  obtain ⟨f', hdvd, hf', hzero⟩ := exists_notMem_eq_poly_away_finite p f hf
    (fun i => (P_f.g ^ m i * q₁ i - P_f.g ^ m i * q₂ i) %ₘ P_f.f)
    (fun _ => 0) (fun i => by rw [Polynomial.map_zero]; exact hmod_zero i)
  refine ⟨f', hdvd, hf', fun i => ?_⟩
  let θ := (awayToAway hdvd).toRingHom
  let P' := P_f.map θ
  let ψ := mapPairHom θ P_f
  have hmod_fg : (P'.g ^ m i * (q₁ i).map θ - P'.g ^ m i * (q₂ i).map θ) %ₘ P'.f = 0 := by
    have h := hzero i
    rw [Polynomial.map_zero, Polynomial.map_modByMonic θ P_f.monic_f, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow] at h
    exact h
  obtain ⟨d, hd⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd P'.monic_f).mp hmod_fg
  have haeval_sub : aeval P'.X (P'.g ^ m i * (q₁ i).map θ - P'.g ^ m i * (q₂ i).map θ) = 0 := by
    rw [hd, map_mul, P'.hasMap_X.1, zero_mul]
  rw [map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at haeval_sub
  have haeval_q : aeval P'.X ((q₁ i).map θ) = aeval P'.X ((q₂ i).map θ) :=
    (P'.hasMap_X.2.pow (m i)).mul_left_cancel haeval_sub
  have hu : ψ (u i) * aeval P'.X P'.g ^ k i = aeval P'.X ((q₁ i).map θ) := by
    rw [← mapPairRingHomTo_aeval θ P_f P' rfl rfl (q₁ i), ← hq₁ i, map_mul, map_pow,
      mapPairRingHomTo_aeval θ P_f P' rfl rfl P_f.g]
    rfl
  have hv : ψ (v i) * aeval P'.X P'.g ^ k i = aeval P'.X ((q₂ i).map θ) := by
    rw [← mapPairRingHomTo_aeval θ P_f P' rfl rfl (q₂ i), ← hq₂ i, map_mul, map_pow,
      mapPairRingHomTo_aeval θ P_f P' rfl rfl P_f.g]
    rfl
  exact (P'.hasMap_X.2.pow (k i)).mul_right_cancel (hu.trans (haeval_q.trans hv.symm))

private lemma presentation_ringHom_ext {R B T : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing T] {n m : ℕ} (P_B : Algebra.Presentation R B (Fin n) (Fin m)) {g₁ g₂ : B →+* T}
    (hr : ∀ r : R, g₁ (algebraMap R B r) = g₂ (algebraMap R B r))
    (hval : ∀ i : Fin n, g₁ (P_B.val i) = g₂ (P_B.val i)) : g₁ = g₂ := by
  ext b
  rw [← P_B.aeval_val_σ b]
  induction P_B.σ b using MvPolynomial.induction_on with
  | C r => simpa [MvPolynomial.algHom_C] using hr r
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, hval i]

private lemma tensor_ringHom_ext_of_presentation {R B C T : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] [CommRing T] {n m : ℕ}
    (P_B : Algebra.Presentation R B (Fin n) (Fin m)) {φ₁ φ₂ : C ⊗[R] B →+* T}
    (hC : ∀ c : C, φ₁ (c ⊗ₜ[R] 1) = φ₂ (c ⊗ₜ[R] 1))
    (hval : ∀ i : Fin n, φ₁ ((1 : C) ⊗ₜ[R] P_B.val i) = φ₂ ((1 : C) ⊗ₜ[R] P_B.val i)) :
    φ₁ = φ₂ := by
  apply Algebra.TensorProduct.ringHom_ext
  · ext c; exact hC c
  · apply presentation_ringHom_ext P_B
    · intro r
      change φ₁ ((1 : C) ⊗ₜ[R] algebraMap R B r) = φ₂ ((1 : C) ⊗ₜ[R] algebraMap R B r)
      rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
      exact hC (algebraMap R C r)
    · intro i; exact hval i

private noncomputable def liftTensorFromPresentation {R B C : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] {n m : ℕ}
    (P_B : Algebra.Presentation R B (Fin n) (Fin m)) (P_C : StandardEtalePair C)
    (w : Fin n → P_C.Ring)
    (hw_rel : ∀ j : Fin m, MvPolynomial.eval₂
      ((algebraMap C P_C.Ring).comp (algebraMap R C)) w (P_B.relation j) = 0) :
    C ⊗[R] B →ₐ[C] P_C.Ring :=
  let : Algebra R P_C.Ring := RingHom.toAlgebra ((algebraMap C P_C.Ring).comp (algebraMap R C))
  have hker : ∀ a ∈ P_B.ker, MvPolynomial.aeval w a = 0 := by
    have hle : P_B.ker ≤ RingHom.ker (MvPolynomial.aeval w).toRingHom := by
      rw [← P_B.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw_rel j
    exact fun a ha => RingHom.mem_ker.mp (hle ha)
  let g_C : C →ₐ[R] P_C.Ring :=
    { toRingHom := algebraMap C P_C.Ring, commutes' := fun _ => rfl }
  let g_B : B →ₐ[R] P_C.Ring :=
    (Ideal.Quotient.liftₐ P_B.ker (MvPolynomial.aeval w) hker).comp
      (P_B.quotientEquiv.restrictScalars R).symm.toAlgHom
  { __ := Algebra.TensorProduct.lift g_C g_B (fun _ _ => Commute.all _ _)
    commutes' := fun c => by simp [g_C] }

private lemma liftTensorFromPresentation_one_tmul_val {R B C : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] {n m : ℕ}
    (P_B : Algebra.Presentation R B (Fin n) (Fin m)) (P_C : StandardEtalePair C)
    (w : Fin n → P_C.Ring)
    (hw_rel : ∀ j : Fin m, MvPolynomial.eval₂
      ((algebraMap C P_C.Ring).comp (algebraMap R C)) w (P_B.relation j) = 0)
    (i : Fin n) :
    liftTensorFromPresentation P_B P_C w hw_rel ((1 : C) ⊗ₜ[R] P_B.val i) = w i := by
  let : Algebra R P_C.Ring := RingHom.toAlgebra ((algebraMap C P_C.Ring).comp (algebraMap R C))
  have hsymm : (P_B.quotientEquiv.restrictScalars R).symm (P_B.val i) =
      Ideal.Quotient.mk P_B.ker (MvPolynomial.X i) :=
    P_B.quotientEquiv.symm_apply_eq.mpr (by simp [Algebra.Generators.algebraMap_apply])
  unfold liftTensorFromPresentation
  dsimp only
  rw [AlgHom.coe_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, hsymm, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X w i)

private lemma liftTensorFromPresentation_comp_tensorMap {R B C D : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] {n m : ℕ}
    (P_B : Algebra.Presentation R B (Fin n) (Fin m)) (θ : C →ₐ[R] D)
    (P_C : StandardEtalePair C) (P_D : StandardEtalePair D)
    (hf : P_C.f.map θ.toRingHom = P_D.f) (hg : P_C.g.map θ.toRingHom = P_D.g)
    (w_C : Fin n → P_C.Ring)
    (hw_C : ∀ j : Fin m, MvPolynomial.eval₂
      ((algebraMap C P_C.Ring).comp (algebraMap R C)) w_C (P_B.relation j) = 0)
    (w_D : Fin n → P_D.Ring)
    (hw_D : ∀ j : Fin m, MvPolynomial.eval₂
      ((algebraMap D P_D.Ring).comp (algebraMap R D)) w_D (P_B.relation j) = 0)
    (hw_eq : ∀ i, mapPairRingHomTo θ.toRingHom P_C P_D hf hg (w_C i) = w_D i)
    (z : C ⊗[R] B) :
    liftTensorFromPresentation P_B P_D w_D hw_D
        (Algebra.TensorProduct.map θ (AlgHom.id R B) z) =
      mapPairRingHomTo θ.toRingHom P_C P_D hf hg
        (liftTensorFromPresentation P_B P_C w_C hw_C z) := by
  have heq :
      (liftTensorFromPresentation P_B P_D w_D hw_D).toRingHom.comp
          (Algebra.TensorProduct.map θ (AlgHom.id R B)).toRingHom =
        (mapPairRingHomTo θ.toRingHom P_C P_D hf hg).comp
          (liftTensorFromPresentation P_B P_C w_C hw_C).toRingHom := by
    apply tensor_ringHom_ext_of_presentation P_B
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, map_one]
      change liftTensorFromPresentation P_B P_D w_D hw_D (algebraMap D _ (θ c)) =
        mapPairRingHomTo θ.toRingHom P_C P_D hf hg
          (liftTensorFromPresentation P_B P_C w_C hw_C (algebraMap C _ c))
      rw [AlgHom.commutes, AlgHom.commutes, mapPairRingHomTo_algebraMap]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
        liftTensorFromPresentation_one_tmul_val]
      exact (hw_eq i).symm
  exact RingHom.congr_fun heq z

private lemma liftPair_comp_mapPairRingHomTo {R B C D : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (θ : C →ₐ[R] D)
    (P_C : StandardEtalePair C) (P_D : StandardEtalePair D)
    (hf : P_C.f.map θ.toRingHom = P_D.f) (hg : P_C.g.map θ.toRingHom = P_D.g)
    (x_C : C ⊗[R] B) (hx_C : P_C.HasMap x_C) (x_D : D ⊗[R] B) (hx_D : P_D.HasMap x_D)
    (hx_eq : Algebra.TensorProduct.map θ (AlgHom.id R B) x_C = x_D) (u : P_C.Ring) :
    P_D.lift x_D hx_D (mapPairRingHomTo θ.toRingHom P_C P_D hf hg u) =
      Algebra.TensorProduct.map θ (AlgHom.id R B) (P_C.lift x_C hx_C u) := by
  let := RingHom.toAlgebra ((algebraMap D (D ⊗[R] B)).comp θ.toRingHom)
  let lhs : P_C.Ring →ₐ[C] D ⊗[R] B :=
    { toRingHom := (P_D.lift x_D hx_D).toRingHom.comp (mapPairRingHomTo θ.toRingHom P_C P_D hf hg)
      commutes' := fun c => by
        change P_D.lift x_D hx_D
          (mapPairRingHomTo θ.toRingHom P_C P_D hf hg (algebraMap C P_C.Ring c)) = _
        rw [mapPairRingHomTo_algebraMap, (P_D.lift x_D hx_D).commutes]
        rfl }
  let rhs : P_C.Ring →ₐ[C] D ⊗[R] B :=
    { toRingHom := (Algebra.TensorProduct.map θ (AlgHom.id R B)).toRingHom.comp
        (P_C.lift x_C hx_C).toRingHom
      commutes' := fun c => by
        change Algebra.TensorProduct.map θ (AlgHom.id R B)
          (P_C.lift x_C hx_C (algebraMap C P_C.Ring c)) = _
        rw [(P_C.lift x_C hx_C).commutes]
        change Algebra.TensorProduct.map θ (AlgHom.id R B) (c ⊗ₜ[R] 1) = (θ c) ⊗ₜ[R] 1
        simp }
  have hX : lhs P_C.X = rhs P_C.X := by
    change P_D.lift x_D hx_D (mapPairRingHomTo θ.toRingHom P_C P_D hf hg P_C.X) =
      Algebra.TensorProduct.map θ (AlgHom.id R B) (P_C.lift x_C hx_C P_C.X)
    rw [mapPairRingHomTo_X, P_D.lift_X, P_C.lift_X, hx_eq]
  exact AlgHom.congr_fun (P_C.hom_ext hX) u

private lemma advance_eval₂_zero {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {nVars mRels : ℕ} (P_B : Algebra.Presentation R B (Fin nVars) (Fin mRels))
    {f f' : R} (hdvd : f ∣ f') (P_f : StandardEtalePair (Localization.Away f))
    (w : Fin nVars → P_f.Ring)
    (hw_rel : ∀ j : Fin mRels, MvPolynomial.eval₂
      ((algebraMap (Localization.Away f) P_f.Ring).comp (algebraMap R (Localization.Away f)))
      w (P_B.relation j) = 0) (j : Fin mRels) :
    MvPolynomial.eval₂
      ((algebraMap (Localization.Away f') (P_f.map (awayToAway hdvd).toRingHom).Ring).comp
        (algebraMap R (Localization.Away f')))
      (fun i => mapPairHom (awayToAway hdvd).toRingHom P_f (w i)) (P_B.relation j) = 0 := by
  have h := congrArg (mapPairHom (awayToAway hdvd).toRingHom P_f) (hw_rel j)
  rw [map_zero, MvPolynomial.hom_eval₂] at h
  have hcomp_R : (mapPairHom (awayToAway hdvd).toRingHom P_f).comp
      ((algebraMap (Localization.Away f) P_f.Ring).comp (algebraMap R (Localization.Away f))) =
      (algebraMap (Localization.Away f') (P_f.map (awayToAway hdvd).toRingHom).Ring).comp
        (algebraMap R (Localization.Away f')) := by
    ext r; simp only [RingHom.comp_apply]
    rw [mapPairHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      (awayToAway hdvd).commutes]
  rwa [hcomp_R] at h

private lemma advance_toAtPrime {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {f f' : R} (hdvd : f ∣ f') (hf : f ∉ p) (hf' : f' ∉ p)
    (P_f : StandardEtalePair (Localization.Away f))
    (P_p : StandardEtalePair (Localization.AtPrime p))
    (hPf : P_f.f.map (toAtPrime p f hf).toRingHom = P_p.f)
    (hPg : P_f.g.map (toAtPrime p f hf).toRingHom = P_p.g) (u : P_f.Ring) :
    mapPairRingHomTo (toAtPrime p f' hf').toRingHom (P_f.map (awayToAway hdvd).toRingHom) P_p
        (by rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p hdvd hf hf', hPf])
        (by rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p hdvd hf hf', hPg])
        (mapPairHom (awayToAway hdvd).toRingHom P_f u) =
      mapPairRingHomTo (toAtPrime p f hf).toRingHom P_f P_p hPf hPg u := by
  have hP'f : (P_f.map (awayToAway hdvd).toRingHom).f.map (toAtPrime p f' hf').toRingHom = P_p.f :=
    by rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p hdvd hf hf', hPf]
  have hP'g : (P_f.map (awayToAway hdvd).toRingHom).g.map (toAtPrime p f' hf').toRingHom = P_p.g :=
    by rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p hdvd hf hf', hPg]
  have hcomp := mapPairRingHomTo_comp (awayToAway hdvd).toRingHom (toAtPrime p f' hf').toRingHom
    P_f (P_f.map (awayToAway hdvd).toRingHom) P_p
    (StandardEtalePair.map_f _ _).symm (StandardEtalePair.map_g _ _).symm hP'f hP'g
  have h := RingHom.congr_fun hcomp u
  rw [RingHom.comp_apply] at h
  dsimp only [mapPairHom]
  rw [h, mapPairRingHomTo_congr (toAtPrime_ringHom_comp p hdvd hf hf') P_f P_p _ _ hPf hPg]

private lemma exists_notMem_lift_standardEtalePair {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] (P_p : StandardEtalePair (Localization.AtPrime p)) :
    ∃ (f : R) (hf : f ∉ p) (P_f : StandardEtalePair (Localization.Away f)),
      P_f.f.map (toAtPrime p f hf).toRingHom = P_p.f ∧
      P_f.g.map (toAtPrime p f hf).toRingHom = P_p.g := by
  classical
  have hf₀ : (1 : R) ∉ p := fun h => ‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).mpr h)
  obtain ⟨f₁, hf₁, _, f₁_poly, hf₁_monic, hf₁_map⟩ :=
    exists_notMem_lift_monic_poly p 1 hf₀ P_p.f P_p.monic_f
  obtain ⟨p₁, p₂, n, hcond_p⟩ := P_p.cond
  obtain ⟨f₂, hf₂, h₁₂, polys_2, hpolys_2⟩ :=
    exists_notMem_lift_poly_finite p f₁ hf₁ ![P_p.g, p₁, p₂]
  let f₂_poly := f₁_poly.map (awayToAway h₁₂).toRingHom
  have hf₂_map : f₂_poly.map (toAtPrime p f₂ hf₂).toRingHom = P_p.f := by
    dsimp only [f₂_poly]; rw [poly_map_toAtPrime_away p h₁₂ hf₁ hf₂, hf₁_map]
  have hcond_eq :
      (f₂_poly.derivative * polys_2 1 + f₂_poly * polys_2 2).map (toAtPrime p f₂ hf₂).toRingHom =
        (polys_2 0 ^ n).map (toAtPrime p f₂ hf₂).toRingHom := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      ← Polynomial.derivative_map, hf₂_map, hpolys_2 0, hpolys_2 1, hpolys_2 2]
    exact hcond_p
  obtain ⟨f₃, h₂₃, hf₃, hcond_3⟩ := exists_notMem_eq_poly_away_finite p f₂ hf₂
    (fun _ : Unit => f₂_poly.derivative * polys_2 1 + f₂_poly * polys_2 2)
    (fun _ : Unit => polys_2 0 ^ n) (fun _ => hcond_eq)
  let P₃ : StandardEtalePair (Localization.Away f₃) :=
    { f := f₂_poly.map (awayToAway h₂₃).toRingHom
      monic_f := (hf₁_monic.map _).map _
      g := (polys_2 0).map (awayToAway h₂₃).toRingHom
      cond := ⟨(polys_2 1).map _, (polys_2 2).map _, n, by simpa using hcond_3 ()⟩ }
  refine ⟨f₃, hf₃, P₃, ?_, ?_⟩
  · dsimp only [P₃]; rw [poly_map_toAtPrime_away p h₂₃ hf₂ hf₃, hf₂_map]
  · dsimp only [P₃]; rw [poly_map_toAtPrime_away p h₂₃ hf₂ hf₃, hpolys_2 0]; rfl

private lemma exists_notMem_lift_hasMap {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (p : Ideal R) [p.IsPrime] (f : R) (hf : f ∉ p)
    (P_f : StandardEtalePair (Localization.Away f))
    (P_p : StandardEtalePair (Localization.AtPrime p))
    (hf_eq : P_f.f.map (toAtPrime p f hf).toRingHom = P_p.f)
    (hg_eq : P_f.g.map (toAtPrime p f hf).toRingHom = P_p.g)
    (x_p : Localization.AtPrime p ⊗[R] B) (hx_p : P_p.HasMap x_p) :
    ∃ (f' : R) (hf' : f' ∉ p) (hdvd : f ∣ f') (x' : Localization.Away f' ⊗[R] B),
      (P_f.map (awayToAway hdvd).toRingHom).HasMap x' ∧
      tensorToAtPrime p f' hf' x' = x_p := by
  obtain ⟨f₁, hf₁, h₀₁, xy₁, hxy₁⟩ := exists_notMem_lift_tensor_atPrime_finite p f hf
    (fun b : Bool => cond b x_p (↑hx_p.2.unit⁻¹ : Localization.AtPrime p ⊗[R] B))
  let P₁ := P_f.map (awayToAway h₀₁).toRingHom
  have hP₁_f : P₁.f.map (toAtPrime p f₁ hf₁).toRingHom = P_p.f := by
    rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p h₀₁ hf hf₁, hf_eq]
  have hP₁_g : P₁.g.map (toAtPrime p f₁ hf₁).toRingHom = P_p.g := by
    rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p h₀₁ hf hf₁, hg_eq]
  have heq0 : tensorToAtPrime p f₁ hf₁ (aeval (xy₁ true) P₁.f) = tensorToAtPrime p f₁ hf₁ 0 := by
    rw [tensorToAtPrime_aeval, hxy₁ true, hP₁_f, map_zero]; exact hx_p.1
  have heq1 : tensorToAtPrime p f₁ hf₁ (aeval (xy₁ true) P₁.g * xy₁ false) =
      tensorToAtPrime p f₁ hf₁ 1 := by
    rw [map_mul, tensorToAtPrime_aeval, hxy₁ true, hxy₁ false, hP₁_g, map_one, mul_comm]
    exact hx_p.2.val_inv_mul
  obtain ⟨f₂, h₁₂, hf₂, hxy₂⟩ := exists_notMem_eq_tensor_away_finite p f₁ hf₁
    (fun b : Bool => cond b (aeval (xy₁ true) P₁.f) (aeval (xy₁ true) P₁.g * xy₁ false))
    (fun b : Bool => cond b 0 1) (fun b => by cases b <;> assumption)
  let hdvd := h₀₁.trans h₁₂
  let x₂ := tensorAwayToAway h₁₂ (xy₁ true)
  let y₂ := tensorAwayToAway h₁₂ (xy₁ false)
  have hP₂_f : (P_f.map (awayToAway hdvd).toRingHom).f = P₁.f.map (awayToAway h₁₂).toRingHom := by
    rw [StandardEtalePair.map_f, StandardEtalePair.map_f, Polynomial.map_map,
      awayToAway_ringHom_comp h₀₁ h₁₂]
  have hP₂_g : (P_f.map (awayToAway hdvd).toRingHom).g = P₁.g.map (awayToAway h₁₂).toRingHom := by
    rw [StandardEtalePair.map_g, StandardEtalePair.map_g, Polynomial.map_map,
      awayToAway_ringHom_comp h₀₁ h₁₂]
  have hx₂_f : aeval x₂ (P_f.map (awayToAway hdvd).toRingHom).f = 0 := by
    have h := hxy₂ true
    dsimp only [tensorAwayToAway, cond] at h
    rw [map_zero, tensorMap_aeval, ← hP₂_f] at h
    exact h
  have hx₂_g : aeval x₂ (P_f.map (awayToAway hdvd).toRingHom).g * y₂ = 1 := by
    have h := hxy₂ false
    dsimp only [tensorAwayToAway, cond] at h
    rw [map_one, map_mul, tensorMap_aeval, ← hP₂_g] at h
    exact h
  refine ⟨f₂, hf₂, hdvd, x₂, ⟨hx₂_f, IsUnit.of_mul_eq_one y₂ hx₂_g⟩, ?_⟩
  rw [show x₂ = tensorAwayToAway h₁₂ (xy₁ true) from rfl, ← AlgHom.comp_apply,
    tensorToAtPrime_comp_tensorAwayToAway p h₁₂ hf₁ hf₂, hxy₁ true]
  rfl

private lemma exists_notMem_lift_presentation_gens {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (p : Ideal R) [p.IsPrime] {nVars mRels : ℕ}
    (P_B : Algebra.Presentation R B (Fin nVars) (Fin mRels))
    (f : R) (hf : f ∉ p) (P_f : StandardEtalePair (Localization.Away f))
    (P_p : StandardEtalePresentation (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] B))
    (hf_eq : P_f.f.map (toAtPrime p f hf).toRingHom = P_p.f)
    (hg_eq : P_f.g.map (toAtPrime p f hf).toRingHom = P_p.g)
    (x_f : Localization.Away f ⊗[R] B) (hx_map : P_f.HasMap x_f)
    (hx_p : tensorToAtPrime p f hf x_f = P_p.x) :
    ∃ (f' : R) (hf' : f' ∉ p) (P' : StandardEtalePair (Localization.Away f'))
      (hP'f : P'.f.map (toAtPrime p f' hf').toRingHom = P_p.f)
      (hP'g : P'.g.map (toAtPrime p f' hf').toRingHom = P_p.g)
      (x' : Localization.Away f' ⊗[R] B) (w' : Fin nVars → P'.Ring),
      P'.HasMap x' ∧ tensorToAtPrime p f' hf' x' = P_p.x ∧
      (∀ j : Fin mRels, MvPolynomial.eval₂
        ((algebraMap (Localization.Away f') P'.Ring).comp (algebraMap R (Localization.Away f')))
        w' (P_B.relation j) = 0) ∧
      (∀ i : Fin nVars, mapPairRingHomTo (toAtPrime p f' hf').toRingHom P' P_p.P hP'f hP'g
        (w' i) = P_p.equivRing ((1 : Localization.AtPrime p) ⊗ₜ[R] P_B.val i)) := by
  let Rp := Localization.AtPrime p
  have hgen_p : ∀ i : Fin nVars, ∃ (q : Rp[X]) (k : ℕ),
      ((1 : Rp) ⊗ₜ[R] P_B.val i) * aeval P_p.x P_p.g ^ k = aeval P_p.x q :=
    fun i => P_p.exists_mul_aeval_x_g_pow_eq_aeval_x ((1 : Rp) ⊗ₜ[R] P_B.val i)
  choose q_p k_p hq_p using hgen_p
  obtain ⟨f₁, hf₁, h₀₁, q₁, hq₁⟩ := exists_notMem_lift_poly_finite p f hf q_p
  let P₁ := P_f.map (awayToAway h₀₁).toRingHom
  have hP₁_f : P₁.f.map (toAtPrime p f₁ hf₁).toRingHom = P_p.f := by
    rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p h₀₁ hf hf₁, hf_eq]
  have hP₁_g : P₁.g.map (toAtPrime p f₁ hf₁).toRingHom = P_p.g := by
    rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p h₀₁ hf hf₁, hg_eq]
  let w₁ : Fin nVars → P₁.Ring := fun i =>
    aeval P₁.X (q₁ i) * (↑P₁.hasMap_X.2.unit⁻¹ : P₁.Ring) ^ k_p i
  have hw₁_atPrime : ∀ i : Fin nVars,
      mapPairRingHomTo (toAtPrime p f₁ hf₁).toRingHom P₁ P_p.P hP₁_f hP₁_g (w₁ i) =
        P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i) := by
    intro i
    have hq_eq : P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i) * aeval P_p.X P_p.g ^ k_p i =
        aeval P_p.X (q_p i) := by
      have h1 : P_p.equivRing (aeval P_p.x P_p.g) = aeval P_p.X P_p.g := by
        have ht := (Polynomial.aeval_algHom_apply P_p.equivRing.toAlgHom P_p.x P_p.g).symm
        rwa [AlgEquiv.coe_toAlgHom, P_p.equivRing_x] at ht
      have h2 : P_p.equivRing (aeval P_p.x (q_p i)) = aeval P_p.X (q_p i) := by
        have ht := (Polynomial.aeval_algHom_apply P_p.equivRing.toAlgHom P_p.x (q_p i)).symm
        rwa [AlgEquiv.coe_toAlgHom, P_p.equivRing_x] at ht
      have h := congrArg P_p.equivRing (hq_p i)
      rwa [map_mul, map_pow, h1, h2] at h
    have hw_map : mapPairRingHomTo (toAtPrime p f₁ hf₁).toRingHom P₁ P_p.P hP₁_f hP₁_g (w₁ i) =
        aeval P_p.X (q_p i) * (↑P_p.P.hasMap_X.2.unit⁻¹ : P_p.Ring) ^ k_p i := by
      dsimp only [w₁]
      rw [map_mul, map_pow, mapPairRingHomTo_aeval, mapPairRingHomTo_inv_g, hq₁ i]
    rw [hw_map]
    apply (P_p.P.hasMap_X.2.pow (k_p i)).mul_right_cancel
    calc
      aeval P_p.X (q_p i) * (↑P_p.P.hasMap_X.2.unit⁻¹) ^ k_p i * aeval P_p.X P_p.g ^ k_p i
          = aeval P_p.X (q_p i) * (↑P_p.P.hasMap_X.2.unit⁻¹ * aeval P_p.X P_p.g) ^ k_p i := by
            rw [mul_assoc, ← mul_pow]
      _ = aeval P_p.X (q_p i) := by simp
      _ = P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i) * aeval P_p.X P_p.g ^ k_p i := hq_eq.symm
  have hrel_atPrime : ∀ j : Fin mRels,
      mapPairRingHomTo (toAtPrime p f₁ hf₁).toRingHom P₁ P_p.P hP₁_f hP₁_g
        (MvPolynomial.eval₂ ((algebraMap (Localization.Away f₁) P₁.Ring).comp
          (algebraMap R (Localization.Away f₁))) w₁ (P_B.relation j)) =
      mapPairRingHomTo (toAtPrime p f₁ hf₁).toRingHom P₁ P_p.P hP₁_f hP₁_g 0 := by
    intro j
    rw [map_zero, MvPolynomial.hom_eval₂]
    have hcomp_R : (mapPairRingHomTo (toAtPrime p f₁ hf₁).toRingHom P₁ P_p.P hP₁_f hP₁_g).comp
        ((algebraMap (Localization.Away f₁) P₁.Ring).comp (algebraMap R (Localization.Away f₁))) =
        (algebraMap Rp P_p.Ring).comp (algebraMap R Rp) := by
      ext r; simp only [RingHom.comp_apply]; rw [mapPairRingHomTo_algebraMap]
      exact congrArg (algebraMap Rp P_p.Ring) ((toAtPrime p f₁ hf₁).commutes r)
    have hw_fn : (fun i => mapPairRingHomTo (toAtPrime p f₁ hf₁).toRingHom P₁ P_p.P hP₁_f hP₁_g
        (w₁ i)) = fun i => P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i) := funext hw₁_atPrime
    rw [hcomp_R, hw_fn]
    have h1 : ∀ q : MvPolynomial (Fin nVars) R,
        MvPolynomial.eval₂ ((algebraMap Rp P_p.Ring).comp (algebraMap R Rp))
          (fun i => P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i)) q =
          P_p.equivRing ((1 : Rp) ⊗ₜ[R] MvPolynomial.aeval P_B.val q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.eval₂_C, RingHom.comp_apply, MvPolynomial.algHom_C,
          ← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
        change algebraMap Rp P_p.Ring (algebraMap R Rp r) =
          P_p.equivRing (algebraMap Rp (Rp ⊗[R] B) (algebraMap R Rp r))
        rw [P_p.equivRing.commutes]
      | add q₁ q₂ h₁ h₂ =>
        rw [MvPolynomial.eval₂_add, map_add, TensorProduct.tmul_add, map_add, h₁, h₂]
      | mul_X q i hq =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X, hq,
          ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h1, P_B.aeval_val_relation, TensorProduct.tmul_zero, map_zero]
  obtain ⟨f₂, h₁₂, hf₂, hrel₂⟩ :=
    exists_notMem_eq_pairRing_away_finite p f₁ hf₁ P₁ P_p.P hP₁_f hP₁_g
      (fun j => MvPolynomial.eval₂ ((algebraMap (Localization.Away f₁) P₁.Ring).comp
        (algebraMap R (Localization.Away f₁))) w₁ (P_B.relation j))
      (fun _ => 0) hrel_atPrime
  let P₂ := P₁.map (awayToAway h₁₂).toRingHom
  have hP₂_f : P₂.f.map (toAtPrime p f₂ hf₂).toRingHom = P_p.f := by
    rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p h₁₂ hf₁ hf₂, hP₁_f]
  have hP₂_g : P₂.g.map (toAtPrime p f₂ hf₂).toRingHom = P_p.g := by
    rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p h₁₂ hf₁ hf₂, hP₁_g]
  let hdvd := h₀₁.trans h₁₂
  let x₂ := tensorAwayToAway hdvd x_f
  have hx₂_map : P₂.HasMap x₂ := by
    have h1 := hasMap_tensorAwayToAway h₀₁ P_f hx_map
    have h2 := hasMap_tensorAwayToAway h₁₂ P₁ h1
    change P₂.HasMap (tensorAwayToAway h₁₂ (tensorAwayToAway h₀₁ x_f)) at h2
    rwa [← AlgHom.comp_apply, tensorAwayToAway_comp h₀₁ h₁₂] at h2
  have hx₂_p : tensorToAtPrime p f₂ hf₂ x₂ = P_p.x := by
    rw [show x₂ = tensorAwayToAway hdvd x_f from rfl, ← AlgHom.comp_apply,
      tensorToAtPrime_comp_tensorAwayToAway p hdvd hf hf₂, hx_p]
  let w₂ : Fin nVars → P₂.Ring := fun i => mapPairHom (awayToAway h₁₂).toRingHom P₁ (w₁ i)
  refine ⟨f₂, hf₂, P₂, hP₂_f, hP₂_g, x₂, w₂, hx₂_map, hx₂_p, fun j => ?_, fun i => ?_⟩
  · have h := hrel₂ j
    rw [map_zero, MvPolynomial.hom_eval₂] at h
    have hcomp_R : (mapPairHom (awayToAway h₁₂).toRingHom P₁).comp
        ((algebraMap (Localization.Away f₁) P₁.Ring).comp (algebraMap R (Localization.Away f₁))) =
        (algebraMap (Localization.Away f₂) P₂.Ring).comp (algebraMap R (Localization.Away f₂)) := by
      ext r; simp only [RingHom.comp_apply]; rw [mapPairHom_algebraMap]
      exact congrArg (algebraMap (Localization.Away f₂) P₂.Ring) ((awayToAway h₁₂).commutes r)
    rwa [hcomp_R] at h
  · rw [advance_toAtPrime p h₁₂ hf₁ hf₂ P₁ P_p.P hP₁_f hP₁_g (w₁ i), hw₁_atPrime i]

/-- Spreading out: if `B` is a finitely presented `R`-algebra and `R_p ⊗[R] B` is standard étale
over `R_p`, then `R_f ⊗[R] B` is standard étale over `R_f` for some `f ∉ p`. -/
theorem exists_notMem_isStandardEtale_localizationAway_tensorProduct {R B : Type*}
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    (p : Ideal R) [p.IsPrime]
    (hp : Algebra.IsStandardEtale (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] B)) :
    ∃ f : R, f ∉ p ∧
      Algebra.IsStandardEtale (Localization.Away f) (Localization.Away f ⊗[R] B) := by
  classical
  obtain ⟨⟨P_p⟩⟩ := hp
  let Rp := Localization.AtPrime p
  obtain ⟨f₁, hf₁, P₁, hP₁_f, hP₁_g⟩ := exists_notMem_lift_standardEtalePair p P_p.P
  obtain ⟨f₂, hf₂, h₁₂, x₂, hx₂_map, hx₂_p⟩ :=
    exists_notMem_lift_hasMap p f₁ hf₁ P₁ P_p.P hP₁_f hP₁_g P_p.x P_p.hasMap
  let P₂ := P₁.map (awayToAway h₁₂).toRingHom
  have hP₂_f : P₂.f.map (toAtPrime p f₂ hf₂).toRingHom = P_p.f := by
    rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p h₁₂ hf₁ hf₂, hP₁_f]
  have hP₂_g : P₂.g.map (toAtPrime p f₂ hf₂).toRingHom = P_p.g := by
    rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p h₁₂ hf₁ hf₂, hP₁_g]
  let P_B := Algebra.Presentation.ofFinitePresentation R B
  let nVars := Algebra.Presentation.ofFinitePresentationVars R B
  let mRels := Algebra.Presentation.ofFinitePresentationRels R B
  obtain ⟨f₃, hf₃, P₃, hP₃_f, hP₃_g, x₃, w₃, hx₃_map, hx₃_p, hw₃_rel, hw₃_p⟩ :=
    exists_notMem_lift_presentation_gens p P_B f₂ hf₂ P₂ P_p hP₂_f hP₂_g x₂ hx₂_map hx₂_p
  let w_p : Fin nVars → P_p.Ring := fun i => P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i)
  have hw_p_rel : ∀ j : Fin mRels, MvPolynomial.eval₂
      ((algebraMap Rp P_p.Ring).comp (algebraMap R Rp)) w_p (P_B.relation j) = 0 := by
    intro j
    have h := congrArg (mapPairRingHomTo (toAtPrime p f₃ hf₃).toRingHom P₃ P_p.P hP₃_f hP₃_g)
      (hw₃_rel j)
    rw [map_zero, MvPolynomial.hom_eval₂] at h
    have hcomp_R : (mapPairRingHomTo (toAtPrime p f₃ hf₃).toRingHom P₃ P_p.P hP₃_f hP₃_g).comp
        ((algebraMap (Localization.Away f₃) P₃.Ring).comp (algebraMap R (Localization.Away f₃))) =
        (algebraMap Rp P_p.Ring).comp (algebraMap R Rp) := by
      ext r; simp only [RingHom.comp_apply]; rw [mapPairRingHomTo_algebraMap]
      exact congrArg (algebraMap Rp P_p.Ring) ((toAtPrime p f₃ hf₃).commutes r)
    rwa [hcomp_R, show (fun i => mapPairRingHomTo (toAtPrime p f₃ hf₃).toRingHom P₃ P_p.P
      hP₃_f hP₃_g (w₃ i)) = w_p from funext hw₃_p] at h
  let ψ_p := liftTensorFromPresentation P_B P_p.P w_p hw_p_rel
  have hψ_p_eq : ∀ z : Rp ⊗[R] B, ψ_p z = P_p.equivRing z := fun z =>
    RingHom.congr_fun (tensor_ringHom_ext_of_presentation P_B (φ₁ := ψ_p.toRingHom)
      (φ₂ := P_p.equivRing.toRingHom)
      (fun c => by
        change ψ_p (algebraMap Rp _ c) = P_p.equivRing (algebraMap Rp _ c)
        rw [ψ_p.commutes, P_p.equivRing.commutes])
      (fun i => liftTensorFromPresentation_one_tmul_val P_B P_p.P w_p hw_p_rel i)) z
  let ψ₃ := liftTensorFromPresentation P_B P₃ w₃ hw₃_rel
  have hψ₃_X_atPrime :
      mapPairRingHomTo (toAtPrime p f₃ hf₃).toRingHom P₃ P_p.P hP₃_f hP₃_g (ψ₃ x₃) =
        mapPairRingHomTo (toAtPrime p f₃ hf₃).toRingHom P₃ P_p.P hP₃_f hP₃_g P₃.X := by
    have hcomm := liftTensorFromPresentation_comp_tensorMap P_B (toAtPrime p f₃ hf₃) P₃ P_p.P
      hP₃_f hP₃_g w₃ hw₃_rel w_p hw_p_rel hw₃_p x₃
    change ψ_p (tensorToAtPrime p f₃ hf₃ x₃) = _ at hcomm
    rw [← hcomm, hx₃_p, hψ_p_eq, P_p.equivRing_x, mapPairRingHomTo_X]
  obtain ⟨f₄, h₃₄, hf₄, hX₄⟩ := exists_notMem_eq_pairRing_away_finite p f₃ hf₃ P₃ P_p.P hP₃_f hP₃_g
    (fun _ : Unit => ψ₃ x₃) (fun _ : Unit => P₃.X) (fun _ => hψ₃_X_atPrime)
  let P₄ := P₃.map (awayToAway h₃₄).toRingHom
  let x₄ := tensorAwayToAway h₃₄ x₃
  have hx₄_map : P₄.HasMap x₄ := hasMap_tensorAwayToAway h₃₄ P₃ hx₃_map
  have hP₄_f : P₄.f.map (toAtPrime p f₄ hf₄).toRingHom = P_p.f := by
    rw [StandardEtalePair.map_f, poly_map_toAtPrime_away p h₃₄ hf₃ hf₄, hP₃_f]
  have hP₄_g : P₄.g.map (toAtPrime p f₄ hf₄).toRingHom = P_p.g := by
    rw [StandardEtalePair.map_g, poly_map_toAtPrime_away p h₃₄ hf₃ hf₄, hP₃_g]
  let w₄ : Fin nVars → P₄.Ring := fun i => mapPairHom (awayToAway h₃₄).toRingHom P₃ (w₃ i)
  have hw₄_rel : ∀ j : Fin mRels, MvPolynomial.eval₂
      ((algebraMap (Localization.Away f₄) P₄.Ring).comp (algebraMap R (Localization.Away f₄)))
      w₄ (P_B.relation j) = 0 := advance_eval₂_zero P_B h₃₄ P₃ w₃ hw₃_rel
  have hw₄_atPrime : ∀ i : Fin nVars,
      mapPairRingHomTo (toAtPrime p f₄ hf₄).toRingHom P₄ P_p.P hP₄_f hP₄_g (w₄ i) = w_p i :=
    fun i => (advance_toAtPrime p h₃₄ hf₃ hf₄ P₃ P_p.P hP₃_f hP₃_g (w₃ i)).trans (hw₃_p i)
  let φ₄ : P₄.Ring →ₐ[Localization.Away f₄] Localization.Away f₄ ⊗[R] B := P₄.lift x₄ hx₄_map
  have hgen_atPrime : ∀ i : Fin nVars,
      tensorToAtPrime p f₄ hf₄ (φ₄ (w₄ i)) =
        tensorToAtPrime p f₄ hf₄ ((1 : Localization.Away f₄) ⊗ₜ[R] P_B.val i) := by
    intro i
    have hcomm := liftPair_comp_mapPairRingHomTo (toAtPrime p f₄ hf₄) P₄ P_p.P hP₄_f hP₄_g
      x₄ hx₄_map P_p.x P_p.hasMap (by
        change tensorToAtPrime p f₄ hf₄ (tensorAwayToAway h₃₄ x₃) = P_p.x
        rw [← AlgHom.comp_apply, tensorToAtPrime_comp_tensorAwayToAway p h₃₄ hf₃ hf₄, hx₃_p])
      (w₄ i)
    change _ = tensorToAtPrime p f₄ hf₄ (φ₄ (w₄ i)) at hcomm
    rw [← hcomm, hw₄_atPrime i]
    change P_p.equivRing.symm (P_p.equivRing ((1 : Rp) ⊗ₜ[R] P_B.val i)) = _
    rw [P_p.equivRing.symm_apply_apply]; simp [tensorToAtPrime]
  obtain ⟨f₅, h₄₅, hf₅, hgen₅⟩ := exists_notMem_eq_tensor_away_finite p f₄ hf₄
    (fun i => φ₄ (w₄ i)) (fun i => (1 : Localization.Away f₄) ⊗ₜ[R] P_B.val i) hgen_atPrime
  let P₅ := P₄.map (awayToAway h₄₅).toRingHom
  let x₅ := tensorAwayToAway h₄₅ x₄
  have hx₅_map : P₅.HasMap x₅ := hasMap_tensorAwayToAway h₄₅ P₄ hx₄_map
  let w₅ : Fin nVars → P₅.Ring := fun i => mapPairHom (awayToAway h₄₅).toRingHom P₄ (w₄ i)
  have hw₅_rel : ∀ j : Fin mRels, MvPolynomial.eval₂
      ((algebraMap (Localization.Away f₅) P₅.Ring).comp (algebraMap R (Localization.Away f₅)))
      w₅ (P_B.relation j) = 0 := advance_eval₂_zero P_B h₄₅ P₄ w₄ hw₄_rel
  let φ₅ : P₅.Ring →ₐ[Localization.Away f₅] Localization.Away f₅ ⊗[R] B := P₅.lift x₅ hx₅_map
  let ψ₅ : Localization.Away f₅ ⊗[R] B →ₐ[Localization.Away f₅] P₅.Ring :=
    liftTensorFromPresentation P_B P₅ w₅ hw₅_rel
  have hφ₅_w : ∀ i : Fin nVars, φ₅ (w₅ i) = (1 : Localization.Away f₅) ⊗ₜ[R] P_B.val i := by
    intro i
    have hcomm := liftPair_comp_mapPairRingHomTo (awayToAway h₄₅) P₄ P₅
      (StandardEtalePair.map_f _ _).symm (StandardEtalePair.map_g _ _).symm
      x₄ hx₄_map x₅ hx₅_map rfl (w₄ i)
    change φ₅ (w₅ i) = tensorAwayToAway h₄₅ (φ₄ (w₄ i)) at hcomm
    rw [hcomm, hgen₅ i]; simp [tensorAwayToAway]
  have hψ₅_x : ψ₅ x₅ = P₅.X := by
    let ψ₄ := liftTensorFromPresentation P_B P₄ w₄ hw₄_rel
    have hψ₄_x : ψ₄ x₄ = P₄.X := by
      have hcomm := liftTensorFromPresentation_comp_tensorMap P_B (awayToAway h₃₄) P₃ P₄
        (StandardEtalePair.map_f _ _).symm (StandardEtalePair.map_g _ _).symm
        w₃ hw₃_rel w₄ hw₄_rel (fun _ => rfl) x₃
      change ψ₄ x₄ = mapPairHom (awayToAway h₃₄).toRingHom P₃ (ψ₃ x₃) at hcomm
      rw [hcomm, hX₄ ()]
      exact mapPairRingHomTo_X (awayToAway h₃₄).toRingHom P₃ _ _ _
    have hcomm := liftTensorFromPresentation_comp_tensorMap P_B (awayToAway h₄₅) P₄ P₅
      (StandardEtalePair.map_f _ _).symm (StandardEtalePair.map_g _ _).symm
      w₄ hw₄_rel w₅ hw₅_rel (fun _ => rfl) x₄
    change ψ₅ x₅ = mapPairHom (awayToAway h₄₅).toRingHom P₄ (ψ₄ x₄) at hcomm
    rw [hcomm, hψ₄_x]
    exact mapPairRingHomTo_X (awayToAway h₄₅).toRingHom P₄ _ _ _
  have hleft : ψ₅.comp φ₅ = AlgHom.id (Localization.Away f₅) P₅.Ring := by
    apply P₅.hom_ext; rw [AlgHom.comp_apply, AlgHom.id_apply, P₅.lift_X, hψ₅_x]
  have hright : φ₅.comp ψ₅ = AlgHom.id (Localization.Away f₅) (Localization.Away f₅ ⊗[R] B) := by
    apply AlgHom.toRingHom_injective
    apply tensor_ringHom_ext_of_presentation P_B
    · intro c
      change φ₅ (ψ₅ (algebraMap (Localization.Away f₅) _ c)) = algebraMap _ _ c
      rw [ψ₅.commutes, φ₅.commutes]
    · intro i
      change φ₅ (ψ₅ ((1 : Localization.Away f₅) ⊗ₜ[R] P_B.val i)) = (1 : _) ⊗ₜ[R] P_B.val i
      rw [liftTensorFromPresentation_one_tmul_val, hφ₅_w i]
  exact ⟨f₅, hf₅, ⟨⟨P₅, x₅, hx₅_map, (AlgEquiv.ofAlgHom φ₅ ψ₅ hright hleft).bijective⟩⟩⟩

end SpreadingOut

/-! ### Patching over `Spec E` and Theorem 2 -/

section Patching

private lemma exists_away_isStandardEtale_of_local_atPrime {R : Type u} {E : Type v}
    [CommRing R] [CommRing E] [Algebra R E] [Algebra.FinitePresentation R E]
    (q : Ideal E) [q.IsPrime]
    (hloc_q :
      let p := q.comap (algebraMap R E)
      let Rp := Localization.AtPrime p
      let Ep := Rp ⊗[R] E
      let mEp := (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp Ep)
      ∃ (k : ℕ) (u : Fin k → Ep),
        Ideal.span (Set.range fun j => Ideal.Quotient.mk mEp (u j)) = ⊤ ∧
        ∀ j, Algebra.IsStandardEtale Rp (Localization.Away (u j))) :
    ∃ (s : E) (f : R), s ∉ q ∧ algebraMap R E f ∣ s ∧
      ∃ (A : Type v) (_ : CommRing A) (_ : Algebra R A)
        (_ : Algebra (Localization.Away f) A)
        (_ : IsScalarTower R (Localization.Away f) A),
        Algebra.IsStandardEtale (Localization.Away f) A ∧
        Nonempty (Localization.Away s ≃ₐ[R] A) := by
  let p := q.comap (algebraMap R E)
  have : p.IsPrime := Ideal.IsPrime.comap (algebraMap R E)
  let Rp := Localization.AtPrime p
  let Ep := Rp ⊗[R] E
  let mRp := IsLocalRing.maximalIdeal Rp
  let mEp := mRp.map (algebraMap Rp Ep)
  obtain ⟨k, u, hu_span, hu_std⟩ := hloc_q
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := Rp) (B := E)
  have : IsLocalization (Algebra.algebraMapSubmonoid E p.primeCompl) Ep :=
    IsLocalization.tensorRight Rp p.primeCompl
  let qEp := q.map (algebraMap E Ep)
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid E p.primeCompl : Set E) (q : Set E) := by
    rw [Set.disjoint_left]
    rintro x ⟨r, hr, rfl⟩ hxq
    exact hr hxq
  have hqEp_ne : qEp ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint
      (Algebra.algebraMapSubmonoid E p.primeCompl) Ep q).mpr hdisj
  have hmEp_le : mEp ≤ qEp := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
    have hrp : r ∈ p := (IsLocalization.AtPrime.mk'_mem_maximal_iff Rp p r s).mp hz
    have hs_inv : IsUnit (algebraMap R Rp s.1 ⊗ₜ[R] (1 : E)) :=
      (IsLocalization.map_units Rp s).map
        (Algebra.TensorProduct.includeLeftRingHom : Rp →+* Ep)
    have hmul : algebraMap Rp Ep (IsLocalization.mk' Rp r s) *
        (algebraMap R Rp s.1 ⊗ₜ[R] (1 : E)) = algebraMap E Ep (algebraMap R E r) := by
      change (IsLocalization.mk' Rp r s ⊗ₜ[R] (1 : E)) * (algebraMap R Rp s.1 ⊗ₜ[R] (1 : E)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, IsLocalization.mk'_spec,
        Algebra.TensorProduct.right_algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply',
        Algebra.TensorProduct.algebraMap_apply]
    obtain ⟨v, hv⟩ := hs_inv.exists_right_inv
    have heq : algebraMap Rp Ep (IsLocalization.mk' Rp r s) =
        v * algebraMap E Ep (algebraMap R E r) := by
      rw [← hmul, mul_left_comm, mul_comm v (algebraMap R Rp s.1 ⊗ₜ[R] (1 : E)), hv, mul_one]
    rw [Ideal.mem_comap, heq]
    exact qEp.mul_mem_left v (Ideal.mem_map_of_mem _ hrp)
  have hex_j : ∃ j : Fin k, u j ∉ qEp := by
    by_contra h
    push Not at h
    let J := qEp.map (Ideal.Quotient.mk mEp)
    have hspan_le : Ideal.span (Set.range fun j => Ideal.Quotient.mk mEp (u j)) ≤ J := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.mem_map_of_mem _ (h j)
    rw [hu_span, top_le_iff] at hspan_le
    have hcomap : J.comap (Ideal.Quotient.mk mEp) = qEp := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hmEp_le]
    exact hqEp_ne (by rw [← hcomap, hspan_le, Ideal.comap_top])
  obtain ⟨j, hj⟩ := hex_j
  obtain ⟨s₀, m, hu_mk⟩ :=
    IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid E p.primeCompl) (u j)
  have hs₀ : s₀ ∉ q := fun hmem =>
    hj (by rw [← hu_mk, IsLocalization.mk'_mem_iff]; exact Ideal.mem_map_of_mem _ hmem)
  obtain ⟨m₀, hm₀, hm_eq⟩ := m.2
  have hassoc : Associated ((1 : Rp) ⊗ₜ[R] s₀) (u j) := by
    have hm_unit : IsUnit (algebraMap R Rp m₀ ⊗ₜ[R] (1 : E)) :=
      (IsLocalization.map_units Rp ⟨m₀, hm₀⟩).map
        (Algebra.TensorProduct.includeLeftRingHom : Rp →+* Ep)
    have hspec : u j * (algebraMap R Rp m₀ ⊗ₜ[R] (1 : E)) = (1 : Rp) ⊗ₜ[R] s₀ := by
      have hs := IsLocalization.mk'_spec' Ep s₀ m
      dsimp only [Ep, Rp, p] at hs
      rw [hu_mk] at hs
      have hmap : algebraMap E Ep m.1 = algebraMap R Rp m₀ ⊗ₜ[R] (1 : E) := by
        rw [← hm_eq, Algebra.TensorProduct.right_algebraMap_apply,
          ← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
      rw [hmap] at hs
      exact mul_comm (algebraMap R Rp m₀ ⊗ₜ[R] (1 : E)) (u j) ▸ hs
    exact Associated.symm ⟨hm_unit.unit, hspec⟩
  have hstd_uj := hu_std j
  have : IsLocalization.Away ((1 : Rp) ⊗ₜ[R] s₀) (Localization.Away (u j)) :=
    (IsLocalization.Away.iff_of_associated hassoc).mpr inferInstance
  let e₁ : Localization.Away ((1 : Rp) ⊗ₜ[R] s₀) ≃ₐ[Rp] Localization.Away (u j) :=
    (IsLocalization.algEquiv (Submonoid.powers ((1 : Rp) ⊗ₜ[R] s₀))
      (Localization.Away ((1 : Rp) ⊗ₜ[R] s₀)) (Localization.Away (u j))).restrictScalars Rp
  let e₂ : Rp ⊗[R] Localization.Away s₀ ≃ₐ[Rp] Localization.Away ((1 : Rp) ⊗ₜ[R] s₀) :=
    IsLocalization.Away.tensorProductEquivTMulRight R Rp s₀ (Localization.Away s₀)
  have hstd_tens : Algebra.IsStandardEtale Rp (Rp ⊗[R] Localization.Away s₀) :=
    Algebra.IsStandardEtale.of_equiv (e₂.trans e₁).symm
  obtain ⟨f_q, hfq, hstd_fq⟩ :=
    exists_notMem_isStandardEtale_localizationAway_tensorProduct (R := R)
      (B := Localization.Away s₀) p hstd_tens
  let s_q : E := s₀ * algebraMap R E f_q
  have hsq : s_q ∉ q := fun h => (‹q.IsPrime›.mem_or_mem h).elim hs₀ hfq
  let A : Type v := Localization.Away s_q
  have hunit_fq : IsUnit (algebraMap R A f_q) := by
    rw [IsScalarTower.algebraMap_apply R E A]
    exact IsLocalization.Away.isUnit_of_dvd s_q (dvd_mul_left (algebraMap R E f_q) s₀)
  let : Algebra (Localization.Away f_q) A :=
    (IsLocalization.Away.liftAlgHom f_q (f := Algebra.ofId R A) hunit_fq).toRingHom.toAlgebra
  have : IsScalarTower R (Localization.Away f_q) A :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.Away.liftAlgHom f_q (f := Algebra.ofId R A) hunit_fq).comp_algebraMap.symm
  let jE : E →ₐ[R] Localization.Away f_q ⊗[R] Localization.Away s₀ :=
    (Algebra.TensorProduct.includeRight (R := R) (A := Localization.Away f_q)
      (B := Localization.Away s₀)).comp (IsScalarTower.toAlgHom R E (Localization.Away s₀))
  have hjE_sq : IsUnit (jE s_q) := by
    have hjE_s₀ : IsUnit (jE s₀) :=
      (IsLocalization.Away.algebraMap_isUnit s₀).map Algebra.TensorProduct.includeRight
    have hjE_fq : IsUnit (jE (algebraMap R E f_q)) := by
      have heq : jE (algebraMap R E f_q) =
          algebraMap R (Localization.Away f_q) f_q ⊗ₜ[R] (1 : Localization.Away s₀) := by
        simp [jE, Algebra.TensorProduct.algebraMap_apply]
      rw [heq]
      exact (IsLocalization.Away.algebraMap_isUnit f_q).map
        (Algebra.TensorProduct.includeLeftRingHom : Localization.Away f_q →+* _)
    rw [show s_q = s₀ * algebraMap R E f_q from rfl, map_mul]
    exact hjE_s₀.mul hjE_fq
  let φ₀ : A →ₐ[R] Localization.Away f_q ⊗[R] Localization.Away s₀ :=
    IsLocalization.Away.liftAlgHom s_q (f := jE) hjE_sq
  let φ : A →ₐ[Localization.Away f_q] Localization.Away f_q ⊗[R] Localization.Away s₀ :=
    { __ := φ₀
      commutes' := fun x => by
        change φ₀ (algebraMap (Localization.Away f_q) A x) =
          algebraMap (Localization.Away f_q) _ x
        have hcomp : (φ₀.comp (IsScalarTower.toAlgHom R (Localization.Away f_q) A)) =
            Algebra.TensorProduct.includeLeft := by
          apply IsLocalization.algHom_ext (Submonoid.powers f_q)
          ext
        exact AlgHom.congr_fun hcomp x }
  have hunit_s₀ : IsUnit (algebraMap E A s₀) :=
    IsLocalization.Away.isUnit_of_dvd s_q (dvd_mul_right s₀ (algebraMap R E f_q))
  let toA : Localization.Away s₀ →ₐ[R] A :=
    IsLocalization.Away.liftAlgHom s₀ (f := IsScalarTower.toAlgHom R E A) hunit_s₀
  let ψ : Localization.Away f_q ⊗[R] Localization.Away s₀ →ₐ[Localization.Away f_q] A :=
    { __ := Algebra.TensorProduct.lift (Algebra.ofId (Localization.Away f_q) A) toA
        (fun _ _ => Commute.all _ _)
      commutes' := fun x => by simp }
  have htoA : ∀ e : E, toA (algebraMap E (Localization.Away s₀) e) = algebraMap E A e :=
    fun e => IsLocalization.Away.lift_eq s₀ hunit_s₀ e
  have hφ : ∀ e : E, φ (algebraMap E A e) =
      (1 : Localization.Away f_q) ⊗ₜ[R] algebraMap E (Localization.Away s₀) e :=
    fun e => IsLocalization.Away.lift_eq s_q hjE_sq e
  have hφψ : φ.comp ψ = AlgHom.id _ (Localization.Away f_q ⊗[R] Localization.Away s₀) := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s₀)
    ext e
    simp [ψ, htoA, hφ]
  have hψφ : ψ.comp φ = AlgHom.id (Localization.Away f_q) A := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s_q)
    ext e
    simp [ψ, htoA, hφ]
  let eqv : Localization.Away f_q ⊗[R] Localization.Away s₀ ≃ₐ[Localization.Away f_q] A :=
    AlgEquiv.ofAlgHom ψ φ hψφ hφψ
  have hstd_A : Algebra.IsStandardEtale (Localization.Away f_q) A :=
    Algebra.IsStandardEtale.of_equiv eqv
  exact ⟨s_q, f_q, hsq, dvd_mul_left (algebraMap R E f_q) s₀, A, inferInstance, inferInstance,
    inferInstance, inferInstance, hstd_A, ⟨AlgEquiv.refl⟩⟩

/-- Global patching over `Spec E`: if `E` is finitely presented over `R` and locally standard
étale at each prime `q` of `E` over `R_{q ∩ R}`, then `E` admits a finite comaximal affine open
cover `E[1 / sᵢ]` dominated by `R[1 / fᵢ]` with `fᵢ` comaximal in `E` and `E[1 / sᵢ]` standard
étale over `R[1 / fᵢ]`. -/
theorem global_standardEtale_of_local_atPrime {R : Type u} {E : Type v}
    [CommRing R] [CommRing E] [Algebra R E] [Algebra.FinitePresentation R E]
    (hloc : ∀ (q : Ideal E) [q.IsPrime],
      let p := q.comap (algebraMap R E)
      let Rp := Localization.AtPrime p
      let Ep := Rp ⊗[R] E
      let mEp := (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp Ep)
      ∃ (k : ℕ) (u : Fin k → Ep),
        Ideal.span (Set.range fun j => Ideal.Quotient.mk mEp (u j)) = ⊤ ∧
        ∀ j, Algebra.IsStandardEtale Rp (Localization.Away (u j))) :
    ∃ (m : ℕ) (s : Fin m → E) (f : Fin m → R),
      Ideal.span (Set.range s) = ⊤ ∧
      Ideal.span (Set.range fun i => algebraMap R E (f i)) = ⊤ ∧
      ∀ i, ∃ (A : Type v) (_ : CommRing A) (_ : Algebra R A)
        (_ : Algebra (Localization.Away (f i)) A)
        (_ : IsScalarTower R (Localization.Away (f i)) A),
        Algebra.IsStandardEtale (Localization.Away (f i)) A ∧
        Nonempty (Localization.Away (s i) ≃ₐ[R] A) := by
  classical
  have hq : ∀ q : { I : Ideal E // I.IsPrime },
      ∃ (s_q : E) (f_q : R), s_q ∉ q.1 ∧ algebraMap R E f_q ∣ s_q ∧
        ∃ (A : Type v) (_ : CommRing A) (_ : Algebra R A)
          (_ : Algebra (Localization.Away f_q) A)
          (_ : IsScalarTower R (Localization.Away f_q) A),
          Algebra.IsStandardEtale (Localization.Away f_q) A ∧
          Nonempty (Localization.Away s_q ≃ₐ[R] A) :=
    fun ⟨q, hqp⟩ => exists_away_isStandardEtale_of_local_atPrime q (hloc q)
  choose s_q f_q hsq hdvd hwit using hq
  have hspan_all : Ideal.span (Set.range s_q) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hsq ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨⟨M, hM.isPrime⟩, rfl⟩))
  obtain ⟨T, hT_sub, hT_span⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan_all
  let e : Fin T.card ≃ T := T.equivFin.symm
  choose q_idx hq_idx using fun i : Fin T.card => hT_sub (e i).2
  let s : Fin T.card → E := fun i => s_q (q_idx i)
  let f : Fin T.card → R := fun i => f_q (q_idx i)
  have hrange_s : Set.range s = (T : Set E) := by
    ext x; refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [s, hq_idx]⟩⟩
    rintro ⟨i, rfl⟩; change s_q (q_idx i) ∈ (T : Set E); rw [hq_idx i]; exact (e i).2
  have hspan_s : Ideal.span (Set.range s) = ⊤ := hrange_s.symm ▸ hT_span
  have hspan_f : Ideal.span (Set.range fun i => algebraMap R E (f i)) = ⊤ := by
    rw [eq_top_iff, ← hspan_s, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := hdvd (q_idx i)
    change s_q (q_idx i) ∈ Ideal.span (Set.range fun i => algebraMap R E (f i))
    rw [hc]
    exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨i, rfl⟩)
  exact ⟨T.card, s, f, hspan_s, hspan_f, fun i => hwit (q_idx i)⟩

/-- Global structure of étale algebras: for any étale `R`-algebra `E`, there exist comaximal
elements `s₁, ..., sₘ ∈ E` and `f₁, ..., fₘ ∈ R` (comaximal in `E`) such that each `E[1 / sᵢ]`
is isomorphic to a standard étale `R[1 / fᵢ]`-algebra. -/
theorem global_structure_etale_away {R : Type u} {E : Type v} [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] :
    ∃ (m : ℕ) (s : Fin m → E) (f : Fin m → R),
      Ideal.span (Set.range s) = ⊤ ∧
      Ideal.span (Set.range fun i => algebraMap R E (f i)) = ⊤ ∧
      ∀ i, ∃ (A : Type v) (_ : CommRing A) (_ : Algebra R A)
        (_ : Algebra (Localization.Away (f i)) A)
        (_ : IsScalarTower R (Localization.Away (f i)) A),
        Algebra.IsStandardEtale (Localization.Away (f i)) A ∧
        Nonempty (Localization.Away (s i) ≃ₐ[R] A) := by
  refine global_standardEtale_of_local_atPrime fun q _ => ?_
  let p := q.comap (algebraMap R E)
  have : p.IsPrime := Ideal.IsPrime.comap (algebraMap R E)
  exact local_structure_etale

end Patching

/-! ### Raynaud's flatness deduction from Theorem 2 -/

section Flatness

/-- Every standard étale `R`-algebra is flat over `R`. -/
theorem flat_of_isStandardEtale {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsStandardEtale R A] : Module.Flat R A := by
  obtain ⟨⟨P⟩⟩ := ‹Algebra.IsStandardEtale R A›
  let e : A ≃ₐ[R] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    P.equivRing.trans P.P.equivAwayAdjoinRoot
  have : Module.Free R (AdjoinRoot P.f) := P.monic_f.free_adjoinRoot
  have : Module.Flat R (AdjoinRoot P.f) := Module.Flat.of_free
  have : Module.Flat (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    IsLocalization.flat (Localization.Away (AdjoinRoot.mk P.f P.g))
      (Submonoid.powers (AdjoinRoot.mk P.f P.g))
  have : Module.Flat R (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    Module.Flat.trans R (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g))
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- Raynaud's flatness deduction: every étale `R`-algebra is flat over `R`, deduced from
`global_structure_etale_away` and `flat_of_isStandardEtale`. -/
theorem flat_of_etale_via_global_structure {R E : Type*} [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] : Module.Flat R E := by
  obtain ⟨m, s, f, hs, _, hcov⟩ := global_structure_etale_away (R := R) (E := E)
  have hflat_loc : ∀ r : Set.range s, Module.Flat R (Localization.Away r.1) := by
    rintro ⟨r, i, rfl⟩
    obtain ⟨A, _, _, _, _, hstd, ⟨e⟩⟩ := hcov i
    have : Module.Flat (Localization.Away (f i)) A :=
      flat_of_isStandardEtale (R := Localization.Away (f i)) (A := A)
    have : Module.Flat R (Localization.Away (f i)) :=
      IsLocalization.flat (Localization.Away (f i)) (Submonoid.powers (f i))
    have : Module.Flat R A := Module.Flat.trans R (Localization.Away (f i)) A
    exact Module.Flat.of_linearEquiv e.toLinearEquiv
  exact Module.flat_of_isLocalized_span E E (Set.range s) hs
    (fun r => Localization.Away r.1) (fun r => Algebra.linearMap E (Localization.Away r.1))
    hflat_loc

end Flatness

end Papers.arxiv_2601_04143
