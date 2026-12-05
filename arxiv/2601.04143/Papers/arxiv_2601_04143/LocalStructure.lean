module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Local structure of étale
   algebra", arXiv:2601.04143v1, https://arxiv.org/abs/2601.04143v1. Original paper copyright (c)
   2026 Thierry Coquand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04143.Presentation
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Ideal.Cotangent

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama

/-!
# Local Structure of Étale Algebras over Local Rings

This module formalizes Section 5 and Theorem 1 (Section 1) of Thierry Coquand's "Local structure of
étale algebra" (`arXiv:2601.04143v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04143.isUnit_derivative_away_adjoinRoot_of_formallyUnramified`:
  Shows that if `(R[X] / (Q))[1 / G]` is formally unramified over `R`, then the image of `Q'` is
  invertible.
* `Papers.arxiv_2601_04143.isStandardEtale_away_adjoinRoot_of_formallyUnramified`:
  Shows that for monic `Q`, any formally unramified algebra `(R[X] / (Q))[1 / G]` is standard
  étale over `R`.
* `Papers.arxiv_2601_04143.isStandardEtale_away_of_algEquiv_away_adjoinRoot`:
  Transfers standard étaleness to any formally unramified `R`-algebra isomorphic to a principal
  localization `((R[X] / (Q))[1 / G])[1 / f]`.
* `Papers.arxiv_2601_04143.exists_section_quotient_ker_sq_of_formallySmooth`:
  Supplies an `R`-algebra section of `S ⧸ I ^ 2 →ₐ[R] E'` whenever `E'` is formally smooth.
* `Papers.arxiv_2601_04143.ker_le_ker_sq_add_smul_of_split_residue`:
  Proves `I ≤ (I ⊔ mS) • I` from a square-zero section and injectivity modulo `m`.
* `Papers.arxiv_2601_04143.exists_away_algEquiv_standardEtale_of_etale_surjection`:
  Applies the unlocalized Nakayama lemma to obtain `f : S` annihilating `ker u` with
  `u f - 1 ∈ mE'` such that `S[1 / f] ≃ₐ[R] E'[1 / u f]` is standard étale.
* `Papers.arxiv_2601_04143.local_structure_etale`:
  Any étale algebra `E` over a local ring `(R, m)` admits residually comaximal elements
  `s : Fin m → E` such that each `E[1 / s i]` is standard étale over `R`.

## Source correspondence

* Section 5 (lines 126–143 of `zmt3.tex`):
  `exists_section_quotient_ker_sq_of_formallySmooth`,
  `ker_le_ker_sq_add_smul_of_split_residue`,
  `isUnit_derivative_away_adjoinRoot_of_formallyUnramified`,
  `isStandardEtale_away_adjoinRoot_of_formallyUnramified`,
  `isStandardEtale_away_of_algEquiv_away_adjoinRoot`, and
  `exists_away_algEquiv_standardEtale_of_etale_surjection`.
* Section 1, Theorem 1 (lines 41–45 of `zmt3.tex`): `local_structure_etale`.

## Formalization notes

* In Section 5 (lines 140–142 of `zmt3.tex`), the paper applies Nakayama's lemma to conclude
  `I = I ^ 2` (and hence `S[1 / f] ≃ E'` with `u f = 1`) from `I / I ^ 2 ≡ 0 (mod m)`. Because
  `mS` need not lie in the Jacobson radical of `S`, that conclusion can fail;
  `ker_le_ker_sq_add_smul_of_split_residue` and
  `exists_away_algEquiv_standardEtale_of_etale_surjection` replace it with `I ≤ (I ⊔ mS) • I` and
  the unlocalized Nakayama lemma, yielding `S[1 / f] ≃ₐ[R] E'[1 / u f]` with `u f ≡ 1 (mod mE')`,
  which suffices for Theorem 1.
-/

public section

namespace Papers.arxiv_2601_04143

open Polynomial

/-! ### Standard étale criterion for formally unramified localized monogenic quotients -/

/-- In a formally unramified localized monogenic quotient `(R[X] / (Q))[1 / G]`, the image of the
derivative `Q'` is a unit. -/
theorem isUnit_derivative_away_adjoinRoot_of_formallyUnramified {R : Type*} [CommRing R]
    (Q G : R[X]) [Algebra.FormallyUnramified R (Localization.Away (AdjoinRoot.mk Q G))] :
    IsUnit (algebraMap (AdjoinRoot Q) (Localization.Away (AdjoinRoot.mk Q G))
      (AdjoinRoot.mk Q Q.derivative)) := by
  let S := Localization.Away (AdjoinRoot.mk Q G)
  let d : S := algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q Q.derivative)
  let I : Ideal S := Ideal.span {d}
  let C := S ⧸ I
  let q : S →ₐ[R] C := Ideal.Quotient.mkₐ R I
  let g : S →ₐ[R] TrivSqZeroExt C C := (TrivSqZeroExt.inlAlgHom R C C).comp q
  let x₀ : S := algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q)
  let x : TrivSqZeroExt C C := g x₀
  let ε : TrivSqZeroExt C C := TrivSqZeroExt.inr (1 : C)
  have hd : q d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))
  have hx₀Q : aeval x₀ Q = 0 := by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hx₀Q' : aeval x₀ Q.derivative = d := by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
  have hxQ : aeval x Q = 0 := by
    rw [aeval_algHom_apply, hx₀Q, map_zero]
  have hxQ' : aeval x Q.derivative = 0 := by
    rw [aeval_algHom_apply, hx₀Q']
    change TrivSqZeroExt.inl (q d) = 0
    simp [hd]
  have hε_sq : ε ^ 2 = 0 := by
    simp [ε, pow_two]
  have hroot : aeval (x + ε) Q = 0 := by
    rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ hε_sq, hxQ, hxQ', zero_mul, add_zero]
  have hroot' : Q.eval₂ (Algebra.ofId R (TrivSqZeroExt C C)) (x + ε) = 0 := by
    simpa [Polynomial.aeval_def] using hroot
  let h₀ : AdjoinRoot Q →ₐ[R] TrivSqZeroExt C C :=
    AdjoinRoot.liftAlgHom Q (Algebra.ofId R (TrivSqZeroExt C C)) (x + ε) hroot'
  have hG_fst : (h₀ (AdjoinRoot.mk Q G)).fst =
      q (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) := by
    have h1 : h₀ (AdjoinRoot.mk Q G) = aeval (x + ε) G := by
      rw [AdjoinRoot.liftAlgHom_mk]
      simp [Polynomial.aeval_def]
    change (TrivSqZeroExt.fstHom R C C) (h₀ (AdjoinRoot.mk Q G)) = _
    rw [h1, ← aeval_algHom_apply]
    have hfst : TrivSqZeroExt.fstHom R C C (x + ε) = q x₀ := by
      simp [x, g, ε]
    rw [hfst, aeval_algHom_apply, aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
  have hG_unit : IsUnit (h₀ (AdjoinRoot.mk Q G)) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hG_fst]
    exact (IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk Q G)).map q.toRingHom
  let h : S →ₐ[R] TrivSqZeroExt C C :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.mk Q G) (f := h₀) hG_unit
  have hh : h x₀ = x + ε := by
    change IsLocalization.Away.liftAlgHom (AdjoinRoot.mk Q G) (f := h₀) hG_unit
      (algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q)) = x + ε
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact AdjoinRoot.liftAlgHom_root Q (Algebra.ofId R (TrivSqZeroExt C C)) (x + ε) hroot'
  have hcomp :
      (TrivSqZeroExt.fstHom R C C).comp g = (TrivSqZeroExt.fstHom R C C).comp h := by
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk Q G))
    apply AdjoinRoot.algHom_ext
    change TrivSqZeroExt.fstHom R C C (g x₀) = TrivSqZeroExt.fstHom R C C (h x₀)
    rw [hh]
    simp [x, g, ε]
  have heq : g = h :=
    Algebra.FormallyUnramified.ext' (TrivSqZeroExt.fstHom R C C).toRingHom
      (⟨2, TrivSqZeroExt.kerIdeal_sq C C⟩ : IsNilpotent (TrivSqZeroExt.kerIdeal C C))
      g h (DFunLike.congr_fun hcomp)
  have h10 : (1 : C) = 0 := by
    have hsnd := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun heq x₀)
    have hg_snd : (g x₀).snd = 0 := rfl
    have hh_snd : (h x₀).snd = 1 := by
      simp [hh, x, g, ε]
    exact (hh_snd.symm.trans hsnd.symm).trans hg_snd
  exact Ideal.span_singleton_eq_top.mp
    ((Ideal.eq_top_iff_one I).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h10))

/-- If `Q : R[X]` is monic and `(R[X] / (Q))[1 / G]` is formally unramified over `R`, then
`(R[X] / (Q))[1 / G]` is a standard étale `R`-algebra. -/
theorem isStandardEtale_away_adjoinRoot_of_formallyUnramified {R : Type*} [CommRing R]
    {Q : R[X]} (hQ : Q.Monic) (G : R[X])
    [Algebra.FormallyUnramified R (Localization.Away (AdjoinRoot.mk Q G))] :
    Algebra.IsStandardEtale R (Localization.Away (AdjoinRoot.mk Q G)) := by
  have hunit : IsUnit (algebraMap (AdjoinRoot Q) (Localization.Away (AdjoinRoot.mk Q G))
      (AdjoinRoot.mk Q Q.derivative)) :=
    isUnit_derivative_away_adjoinRoot_of_formallyUnramified Q G
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (AdjoinRoot.mk Q G)).mp hunit
  obtain ⟨a, ha⟩ := hn
  obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective a
  have hmk : AdjoinRoot.mk Q (G ^ n) = AdjoinRoot.mk Q (Q.derivative * p₁) := by
    simpa [map_pow, map_mul] using ha
  obtain ⟨p₂, hp₂⟩ := AdjoinRoot.mk_eq_mk.mp hmk
  have hcond : ∃ p₁ p₂ n, Q.derivative * p₁ + Q * p₂ = G ^ n :=
    ⟨p₁, p₂, n, by linear_combination -hp₂⟩
  let P : StandardEtalePair R := ⟨Q, hQ, G, hcond⟩
  have heqv : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk Q G) := P.equivAwayAdjoinRoot
  exact Algebra.IsStandardEtale.of_equiv heqv

/-- If `S = (R[X] / (Q))[1 / G]` with `Q` monic, `f : S`, and `S[1 / f] ≃ₐ[R] T` with `T` formally
unramified over `R`, then `T` is a standard étale `R`-algebra. -/
theorem isStandardEtale_away_of_algEquiv_away_adjoinRoot {R T : Type*} [CommRing R]
    [CommRing T] [Algebra R T] {Q G : R[X]} (hQ : Q.Monic)
    (f : Localization.Away (AdjoinRoot.mk Q G)) (e : Localization.Away f ≃ₐ[R] T)
    [Algebra.FormallyUnramified R T] :
    Algebra.IsStandardEtale R T := by
  let S := Localization.Away (AdjoinRoot.mk Q G)
  obtain ⟨k, w, hw⟩ := IsLocalization.Away.surj (AdjoinRoot.mk Q G) f
  obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective w
  let S' := Localization.Away (AdjoinRoot.mk Q (G * H))
  let toLocF : AdjoinRoot Q →ₐ[R] Localization.Away f :=
    (IsScalarTower.toAlgHom R S (Localization.Away f)).comp
      (IsScalarTower.toAlgHom R (AdjoinRoot Q) S)
  have hunit_G_f : IsUnit (toLocF (AdjoinRoot.mk Q G)) := by
    change IsUnit (algebraMap S (Localization.Away f)
      (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)))
    exact (IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk Q G)).map _
  have hunit_H_f : IsUnit (toLocF (AdjoinRoot.mk Q H)) := by
    change IsUnit (algebraMap S (Localization.Away f)
      (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q H)))
    rw [← hw, map_mul, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).mul (hunit_G_f.pow k)
  have hunit_GH_f : IsUnit (toLocF (AdjoinRoot.mk Q (G * H))) := by
    rw [map_mul, map_mul]
    exact hunit_G_f.mul hunit_H_f
  let φ : S' →ₐ[R] Localization.Away f :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.mk Q (G * H)) (f := toLocF) hunit_GH_f
  have hunit_G_S' : IsUnit (algebraMap (AdjoinRoot Q) S' (AdjoinRoot.mk Q G)) :=
    IsLocalization.Away.isUnit_of_dvd (AdjoinRoot.mk Q (G * H))
      ⟨AdjoinRoot.mk Q H, map_mul _ G H⟩
  have hunit_H_S' : IsUnit (algebraMap (AdjoinRoot Q) S' (AdjoinRoot.mk Q H)) :=
    IsLocalization.Away.isUnit_of_dvd (AdjoinRoot.mk Q (G * H))
      ⟨AdjoinRoot.mk Q G, by rw [map_mul, mul_comm]⟩
  let toS' : S →ₐ[R] S' :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.mk Q G)
      (f := IsScalarTower.toAlgHom R (AdjoinRoot Q) S') hunit_G_S'
  have hunit_f_S' : IsUnit (toS' f) := by
    have hmul : toS' f * toS' (algebraMap (AdjoinRoot Q) S (AdjoinRoot.mk Q G)) ^ k =
        algebraMap (AdjoinRoot Q) S' (AdjoinRoot.mk Q H) := by
      rw [← map_pow, ← map_mul, hw]
      exact IsLocalization.Away.lift_eq (AdjoinRoot.mk Q G) hunit_G_S' (AdjoinRoot.mk Q H)
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hunit_H_S')
  let ψ : Localization.Away f →ₐ[R] S' :=
    IsLocalization.Away.liftAlgHom f (f := toS') hunit_f_S'
  have hφ_root : φ (algebraMap (AdjoinRoot Q) S' (AdjoinRoot.root Q)) =
      algebraMap S (Localization.Away f) (algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q)) := by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hψ_root : ψ (algebraMap S (Localization.Away f)
      (algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q))) =
      algebraMap (AdjoinRoot Q) S' (AdjoinRoot.root Q) := by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact IsLocalization.Away.lift_eq (AdjoinRoot.mk Q G) hunit_G_S' (AdjoinRoot.root Q)
  have hφψ : φ.comp ψ = AlgHom.id R (Localization.Away f) := by
    apply IsLocalization.algHom_ext (Submonoid.powers f)
    change (φ.comp ψ).comp (IsScalarTower.toAlgHom R S (Localization.Away f)) =
      (AlgHom.id R (Localization.Away f)).comp (IsScalarTower.toAlgHom R S (Localization.Away f))
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk Q G))
    apply AdjoinRoot.algHom_ext
    change φ (ψ (algebraMap S (Localization.Away f)
      (algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q)))) =
      algebraMap S (Localization.Away f) (algebraMap (AdjoinRoot Q) S (AdjoinRoot.root Q))
    rw [hψ_root, hφ_root]
  have hψφ : ψ.comp φ = AlgHom.id R S' := by
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk Q (G * H)))
    apply AdjoinRoot.algHom_ext
    change ψ (φ (algebraMap (AdjoinRoot Q) S' (AdjoinRoot.root Q))) =
      algebraMap (AdjoinRoot Q) S' (AdjoinRoot.root Q)
    rw [hφ_root, hψ_root]
  let eqv : S' ≃ₐ[R] Localization.Away f := AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have : Algebra.FormallyUnramified R S' :=
    Algebra.FormallyUnramified.of_equiv (eqv.trans e).symm
  have : Algebra.IsStandardEtale R S' :=
    isStandardEtale_away_adjoinRoot_of_formallyUnramified hQ (G * H)
  exact Algebra.IsStandardEtale.of_equiv (eqv.trans e)

/-! ### Section 5: Split square-zero exact sequence and repaired Nakayama step -/

/-- If `E'` is formally smooth over `R` and `u : S →ₐ[R] E'` is a surjective `R`-algebra
homomorphism with kernel `I`, then the induced square-zero quotient map `S ⧸ I ^ 2 →ₐ[R] E'`
admits an `R`-algebra section. -/
theorem exists_section_quotient_ker_sq_of_formallySmooth {R S E' : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [CommRing E'] [Algebra R E'] [Algebra.FormallySmooth R E']
    (u : S →ₐ[R] E') (hu : Function.Surjective u) :
    ∃ σ : E' →ₐ[R] S ⧸ RingHom.ker u.toRingHom ^ 2,
      u.kerSquareLift.comp σ = AlgHom.id R E' := by
  have hsurj : Function.Surjective u.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hu
  have hnil : IsNilpotent (RingHom.ker u.kerSquareLift.toRingHom) :=
    ⟨2, by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]; rfl⟩
  exact ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R E') u.kerSquareLift hsurj hnil,
    Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id R E') u.kerSquareLift hsurj hnil⟩

/-- If `u : S →ₐ[R] E'` over a local ring `(R, m)` induces an injective map modulo `m` and the
quotient map `S ⧸ (ker u) ^ 2 →ₐ[R] E'` admits an `R`-algebra section, then
`ker u ≤ (ker u ⊔ mS) • ker u` (equivalently `I ≤ I ^ 2 + mS * I`). -/
theorem ker_le_ker_sq_add_smul_of_split_residue {R S E' : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [CommRing E'] [Algebra R E'] (u : S →ₐ[R] E')
    (hu_inj : ∀ x : S,
      u x ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R E') →
        x ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
    (σ : E' →ₐ[R] S ⧸ RingHom.ker u.toRingHom ^ 2)
    (hσ : u.kerSquareLift.comp σ = AlgHom.id R E') :
    let I := RingHom.ker u.toRingHom
    let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    I ≤ (I ⊔ mS) • I := by
  intro I mS x hxI
  have hx_mS : x ∈ mS := hu_inj x (by
    have hux : u x = 0 := hxI
    rw [hux]
    exact Ideal.zero_mem _)
  let π : S →ₐ[R] S ⧸ I ^ 2 := Ideal.Quotient.mkₐ R (I ^ 2)
  have hlift : ∀ y ∈ mS, ∃ z ∈ mS, π z = σ (u y) ∧ y - z ∈ mS * I := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨algebraMap R S r, Ideal.mem_map_of_mem _ hr, ?_, by simp⟩
      rw [π.commutes, u.commutes, σ.commutes]
    · exact ⟨0, mS.zero_mem, by rw [map_zero, map_zero, map_zero], by simp⟩
    · rintro y₁ y₂ _ _ ⟨z₁, hz₁, hπ₁, hdiff₁⟩ ⟨z₂, hz₂, hπ₂, hdiff₂⟩
      refine ⟨z₁ + z₂, mS.add_mem hz₁ hz₂, ?_, ?_⟩
      · rw [map_add, hπ₁, hπ₂, ← map_add, ← map_add]
      · simpa [sub_add_sub_comm] using (mS * I).add_mem hdiff₁ hdiff₂
    · rintro s y _ ⟨z, hz, hπ, hdiff⟩
      rw [smul_eq_mul]
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) (σ (u s))
      have hst : s - t ∈ I := by
        rw [RingHom.mem_ker, map_sub]
        change u s - u t = 0
        have hut : u t = u s := by
          calc
            u t = u.kerSquareLift (Ideal.Quotient.mk (I ^ 2) t) :=
              (AlgHom.kerSquareLift_mk u t).symm
            _ = (u.kerSquareLift.comp σ) (u s) := by rw [ht]; rfl
            _ = u s := by rw [hσ, AlgHom.id_apply]
        rw [hut, sub_self]
      refine ⟨t * z, mS.mul_mem_left t hz, ?_, ?_⟩
      · have ht' : π t = σ (u s) := ht
        rw [map_mul, ht', hπ, ← map_mul, ← map_mul]
      · have hdecomp : s * y - t * z = s * (y - z) + z * (s - t) := by ring
        rw [hdecomp]
        exact (mS * I).add_mem ((mS * I).mul_mem_left s hdiff) (Ideal.mul_mem_mul hz hst)
  obtain ⟨z, _, hz_mk, hz_diff⟩ := hlift x hx_mS
  have hux : u x = 0 := hxI
  have hz_sq : z ∈ I ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π z = 0
    rw [hz_mk, hux, map_zero]
  rw [Ideal.smul_eq_mul, Ideal.sup_mul, ← pow_two]
  have hx_eq : x = z + (x - z) := (add_sub_cancel z x).symm
  rw [hx_eq]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hz_sq) (Ideal.mem_sup_right hz_diff)

/-- Given a local ring `(R, m)`, a monic `Q : R[X]`, `S = (R[X] / (Q))[1 / G]`, an étale
`R`-algebra `E'`, and a surjection `u : S →ₐ[R] E'` inducing an isomorphism modulo `m`, there
exists `f : S` with `f - 1 ∈ ker u ⊔ mS`, `u f - 1 ∈ mE'`, `f` annihilating `ker u`, inducing
an `R`-algebra isomorphism `S[1 / f] ≃ₐ[R] E'[1 / u f]`, and making `E'[1 / u f]` standard
étale over `R`. -/
theorem exists_away_algEquiv_standardEtale_of_etale_surjection {R E' : Type*} [CommRing R]
    [IsLocalRing R] [CommRing E'] [Algebra R E'] [Algebra.Etale R E'] {Q G : R[X]}
    (hQ : Q.Monic) (u : Localization.Away (AdjoinRoot.mk Q G) →ₐ[R] E')
    (hu_surj : Function.Surjective u)
    (hu_bar :
      let S := Localization.Away (AdjoinRoot.mk Q G)
      let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
      let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
      Function.Bijective (Ideal.quotientMap (I := mS) mE' u.toRingHom (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
        simp [mE']))) :
    let S := Localization.Away (AdjoinRoot.mk Q G)
    let I := RingHom.ker u.toRingHom
    let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
    ∃ f : S,
      f - 1 ∈ I ⊔ mS ∧
      u f - 1 ∈ mE' ∧
      (∀ x ∈ I, f * x = 0) ∧
      Function.Bijective
        (IsLocalization.Away.mapₐ (Localization.Away f) (Localization.Away (u f)) u f) ∧
      Algebra.IsStandardEtale R (Localization.Away (u f)) := by
  intro S I mS mE'
  have : Algebra.FinitePresentation R S := inferInstance
  have hIfg : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective u hu_surj
  obtain ⟨σ, hσ⟩ := exists_section_quotient_ker_sq_of_formallySmooth u hu_surj
  have hu_inj : ∀ x : S, u x ∈ mE' → x ∈ mS := by
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hu_bar.1
    rw [map_zero, Ideal.quotientMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hI_le : I ≤ (I ⊔ mS) • I := ker_le_ker_sq_add_smul_of_split_residue u hu_inj σ hσ
  obtain ⟨f, hf_sub, hf_smul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (I ⊔ mS) I hIfg hI_le
  have hf_ann : ∀ x ∈ I, f * x = 0 := fun x hx => hf_smul x hx
  have huf_sub : u f - 1 ∈ mE' := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hf_sub
    have hau : u a = 0 := ha
    have hbu : u b ∈ mE' := by
      have hmSE : mS ≤ mE'.comap u.toRingHom := by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
        have hcomp : u.toRingHom.comp (algebraMap R S) = algebraMap R E' := by
          ext r; exact u.commutes r
        rw [hcomp]
      exact hmSE hb
    have huf_eq : u f - 1 = u b := by
      calc
        u f - 1 = u (f - 1) := by rw [map_sub, map_one]
        _ = u (a + b) := by rw [hab]
        _ = u b := by rw [map_add, hau, zero_add]
    rw [huf_eq]
    exact hbu
  have hbij : Function.Bijective
      (IsLocalization.Away.mapₐ (Localization.Away f) (Localization.Away (u f)) u f) := by
    refine ⟨?_, IsLocalization.Away.mapₐ_surjective_of_surjective f hu_surj⟩
    change Function.Injective (Localization.awayMap u.toRingHom f)
    rw [Localization.awayMap_injective_iff]
    intro a ha
    exact ⟨1, by simpa using hf_ann a ha⟩
  let eLoc : Localization.Away f ≃ₐ[R] Localization.Away (u f) :=
    AlgEquiv.ofBijective _ hbij
  have hstd : Algebra.IsStandardEtale R (Localization.Away (u f)) :=
    isStandardEtale_away_of_algEquiv_away_adjoinRoot hQ f eLoc
  exact ⟨f, hf_sub, huf_sub, hf_ann, hbij, hstd⟩

/-! ### Section 1: Local structure of étale algebras over local rings -/

private noncomputable def awayMulAlgEquivOfSurj {R E : Type*} [CommRing R] [CommRing E]
    [Algebra R E] (t : E) (uf : Localization.Away t) (k : ℕ) (v : E)
    (huv : uf * algebraMap E (Localization.Away t) t ^ k =
      algebraMap E (Localization.Away t) v) :
    Localization.Away (t * v) ≃ₐ[R] Localization.Away uf := by
  let Et := Localization.Away t
  let j : E →ₐ[R] Localization.Away uf :=
    (IsScalarTower.toAlgHom R Et (Localization.Away uf)).comp (IsScalarTower.toAlgHom R E Et)
  have hunit_t : IsUnit (j t) := by
    change IsUnit (algebraMap Et (Localization.Away uf) (algebraMap E Et t))
    exact (IsLocalization.Away.algebraMap_isUnit t).map _
  have hunit_v : IsUnit (j v) := by
    have hv_eq : j v = algebraMap Et (Localization.Away uf) uf * j t ^ k := by
      change algebraMap Et (Localization.Away uf) (algebraMap E Et v) = _
      rw [← huv, map_mul, map_pow]
      rfl
    rw [hv_eq]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away uf) uf).mul
      (hunit_t.pow k)
  have hunit_tv : IsUnit (j (t * v)) := by
    rw [map_mul]
    exact hunit_t.mul hunit_v
  let φ : Localization.Away (t * v) →ₐ[R] Localization.Away uf :=
    IsLocalization.Away.liftAlgHom (t * v) (f := j) hunit_tv
  have hunit_t_tv : IsUnit (algebraMap E (Localization.Away (t * v)) t) :=
    IsLocalization.Away.isUnit_of_dvd (t * v) (dvd_mul_right t v)
  let ψ₀ : Et →ₐ[R] Localization.Away (t * v) :=
    IsLocalization.Away.liftAlgHom t (f := IsScalarTower.toAlgHom R E _) hunit_t_tv
  have hunit_uf : IsUnit (ψ₀ uf) := by
    have hmul : ψ₀ uf * ψ₀ (algebraMap E Et t) ^ k =
        algebraMap E (Localization.Away (t * v)) v := by
      rw [← map_pow, ← map_mul, huv]
      exact IsLocalization.Away.lift_eq t hunit_t_tv v
    have hunit_v_tv : IsUnit (algebraMap E (Localization.Away (t * v)) v) :=
      IsLocalization.Away.isUnit_of_dvd (t * v) (dvd_mul_left v t)
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hunit_v_tv)
  let ψ : Localization.Away uf →ₐ[R] Localization.Away (t * v) :=
    IsLocalization.Away.liftAlgHom uf (f := ψ₀) hunit_uf
  have hψ₀_eq : ∀ x : E, ψ₀ (algebraMap E Et x) = algebraMap E (Localization.Away (t * v)) x :=
    fun x => IsLocalization.Away.lift_eq t hunit_t_tv x
  have hψ_eq : ∀ x : E, ψ (algebraMap Et (Localization.Away uf) (algebraMap E Et x)) =
      algebraMap E (Localization.Away (t * v)) x := by
    intro x
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact hψ₀_eq x
  have hφ_eq : ∀ x : E, φ (algebraMap E (Localization.Away (t * v)) x) =
      algebraMap Et (Localization.Away uf) (algebraMap E Et x) := by
    intro x
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers uf)
    change (φ.comp ψ).comp (IsScalarTower.toAlgHom R Et (Localization.Away uf)) =
      (AlgHom.id R (Localization.Away uf)).comp
        (IsScalarTower.toAlgHom R Et (Localization.Away uf))
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    ext x
    change φ (ψ (algebraMap Et (Localization.Away uf) (algebraMap E Et x))) =
      algebraMap Et (Localization.Away uf) (algebraMap E Et x)
    rw [hψ_eq, hφ_eq]
  · apply IsLocalization.algHom_ext (Submonoid.powers (t * v))
    ext x
    change ψ (φ (algebraMap E (Localization.Away (t * v)) x)) =
      algebraMap E (Localization.Away (t * v)) x
    rw [hφ_eq, hψ_eq]

/-- Local structure of étale algebras: if `E` is an étale algebra over a local ring `(R, m)`,
there exist elements `s : Fin m → E` whose images generate the unit ideal in `E / mE` such that
each localization `E[1 / s i]` is a standard étale `R`-algebra. -/
theorem local_structure_etale {R E : Type*} [CommRing R] [IsLocalRing R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] :
    ∃ (m : ℕ) (s : Fin m → E),
      Ideal.span (Set.range fun i =>
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R E)) (s i)) = ⊤ ∧
      ∀ i, Algebra.IsStandardEtale R (Localization.Away (s i)) := by
  classical
  let mR := IsLocalRing.maximalIdeal R
  let mE := mR.map (algebraMap R E)
  obtain ⟨n, t, hspan_t, hcand⟩ :=
    exists_candidate_surjection_of_unramified (R := R) (E := E)
  have hstep : ∀ i : Fin n, ∃ s_i : E,
      (∃ K : ℕ, Ideal.Quotient.mk mE (t i) ^ K ∈ Ideal.span {Ideal.Quotient.mk mE s_i}) ∧
      Algebra.IsStandardEtale R (Localization.Away s_i) := by
    intro i
    obtain ⟨Q, G, u, hQ, hu_surj, hu_bar⟩ := hcand i
    obtain ⟨f, _, huf_sub, _, _, hstd⟩ :=
      exists_away_algEquiv_standardEtale_of_etale_surjection hQ u hu_surj hu_bar
    let Et := Localization.Away (t i)
    obtain ⟨k, v, hv⟩ := IsLocalization.Away.surj (t i) (u f)
    have hmem_mE : u f - 1 ∈ mE.map (algebraMap E Et) := by
      have hm_eq : mE.map (algebraMap E Et) = mR.map (algebraMap R Et) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R E Et]
      rw [hm_eq]
      exact huf_sub
    obtain ⟨⟨⟨a, ha⟩, ⟨_, m₀, hm₀⟩⟩, ha_eq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (t i)) Et).mp hmem_mE
    have ha_eq' : (u f - 1) * algebraMap E Et (t i) ^ m₀ = algebraMap E Et a := by
      simpa [← hm₀] using ha_eq
    have hmul_eq :
        algebraMap E Et ((v - t i ^ k) * t i ^ m₀) = algebraMap E Et (a * t i ^ k) := by
      calc
        algebraMap E Et ((v - t i ^ k) * t i ^ m₀)
            = (algebraMap E Et v - algebraMap E Et (t i) ^ k) *
                algebraMap E Et (t i) ^ m₀ := by simp [map_sub, map_mul, map_pow]
        _ = (u f * algebraMap E Et (t i) ^ k - algebraMap E Et (t i) ^ k) *
              algebraMap E Et (t i) ^ m₀ := by rw [hv]
        _ = ((u f - 1) * algebraMap E Et (t i) ^ m₀) * algebraMap E Et (t i) ^ k := by ring
        _ = algebraMap E Et a * algebraMap E Et (t i) ^ k := by rw [ha_eq']
        _ = algebraMap E Et (a * t i ^ k) := by rw [map_mul, map_pow]
    obtain ⟨N, hN⟩ := IsLocalization.Away.exists_of_eq (t i) hmul_eq
    have hpow_E :
        t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1) = t i ^ (N + k + 1) * a := by
      have hN' := congrArg (t i * ·) hN
      calc
        t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1)
            = t i * (t i ^ N * ((v - t i ^ k) * t i ^ m₀)) := by ring
        _ = t i * (t i ^ N * (a * t i ^ k)) := hN'
        _ = t i ^ (N + k + 1) * a := by ring
    have hpow_bar :
        Ideal.Quotient.mk mE (t i) ^ (N + m₀ + k + 1) =
          Ideal.Quotient.mk mE (t i) ^ (N + m₀) * Ideal.Quotient.mk mE (t i * v) := by
      have hm : t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1) ∈ mE := by
        rw [hpow_E]
        exact mE.mul_mem_left _ ha
      have h0 : Ideal.Quotient.mk mE (t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at h0
      exact h0.symm
    have hspan_mem :
        Ideal.Quotient.mk mE (t i) ^ (N + m₀ + k + 1) ∈
          Ideal.span {Ideal.Quotient.mk mE (t i * v)} := by
      rw [hpow_bar]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    let eqv : Localization.Away (t i * v) ≃ₐ[R] Localization.Away (u f) :=
      awayMulAlgEquivOfSurj (t i) (u f) k v hv
    exact ⟨t i * v, ⟨N + m₀ + k + 1, hspan_mem⟩, Algebra.IsStandardEtale.of_equiv eqv.symm⟩
  choose s hpow hstd using hstep
  refine ⟨n, s, ?_, hstd⟩
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  apply hM.ne_top
  rw [eq_top_iff, ← hspan_t, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨K, hK⟩ := hpow i
  have hK' : Ideal.Quotient.mk mE (t i) ^ K ∈ M :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hle (Ideal.subset_span ⟨i, rfl⟩)))) hK
  exact hM.isPrime.mem_of_pow_mem K hK'

end Papers.arxiv_2601_04143
