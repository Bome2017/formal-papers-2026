module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Luca Mesiti, "Detecting
   Essential Ideals in Polynomial Rings", arXiv:2608.14411, https://arxiv.org/abs/2608.14411.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Papers.arxiv_2608_14411.GeneralNoetherian

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceGlue
import PaperLib.RingTheory.AdicCompletion.Dimension
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Essential Ideals over Ideal-Adic Completions of Excellent Rings

Formalizes Section 4 of Goswami and Mesiti, *Detecting Essential Ideals in Polynomial Rings*
(`arXiv:2608.14411`):
- flat base change of associated primes `associatedPrimes B B = ⋃ p ∈ associatedPrimes A A,
  associatedPrimes B (B ⧸ p.map (algebraMap A B))` over Noetherian rings;
- vanishing of extensions of primes comaximal with `I` in `AdicCompletion I A`;
- reducedness of `AdicCompletion I A ⧸ p.map (algebraMap A (AdicCompletion I A))` for prime ideals
  `p` of an excellent ring `A`;
- exact identification of `associatedPrimes (AdicCompletion I A) (AdicCompletion I A)` with the
  minimal primes of `AdicCompletion I A` over `p.map (algebraMap A (AdicCompletion I A))` for
  `p ∈ associatedPrimes A A` with `p ⊔ I ≠ ⊤`, yielding the essential-ideal detection criterion
  for `MvPolynomial Λ (AdicCompletion I A)`.

## Main declarations

* `Papers.arxiv_2608_14411.associatedPrimes_flat_eq_biUnion`: associated primes of a Noetherian
  flat algebra decompose over the associated primes of the base.
* `Papers.arxiv_2608_14411.isReduced_adicCompletion_of_isGRing`: the `J`-adic completion of a
  reduced `G`-ring is reduced.
* `Papers.arxiv_2608_14411.isReduced_adicCompletion_quotient_map`: for an excellent ring `A` and
  a prime ideal `p`, `AdicCompletion I A ⧸ p.map (algebraMap A (AdicCompletion I A))` is reduced.
* `Papers.arxiv_2608_14411.associatedPrimes_adicCompletion_eq`: exact description of
  `associatedPrimes (AdicCompletion I A) (AdicCompletion I A)` in terms of minimal primes over
  extensions of associated primes of `A` not comaximal with `I`.
* `Papers.arxiv_2608_14411.isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes_map`:
  essential-ideal detection in `MvPolynomial Λ (AdicCompletion I A)` for an excellent ring `A`.

## Source correspondence

* `arxiv_version.tex`:
  * `\label{theorexcellentcompletions}`:
    `associatedPrimes_adicCompletion_eq`,
    `isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes_map`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial TensorProduct

namespace Papers.arxiv_2608_14411

section FlatAssociatedPrimes

/-- The `B`-linear isomorphism `B ⧸ J.map (algebraMap A B) ≃ₗ[B] B ⊗[A] (A ⧸ J)` for an
`A`-algebra `B` and an ideal `J : Ideal A`. -/
private noncomputable def quotIdealMapLinearEquivTensor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (J : Ideal A) :
    (B ⧸ J.map (algebraMap A B)) ≃ₗ[B] B ⊗[A] (A ⧸ J) := by
  let g : B →ₗ[B] B ⊗[A] (A ⧸ J) :=
    { toFun := fun b ↦ b ⊗ₜ[A] (1 : A ⧸ J)
      map_add' := fun x y ↦ add_tmul x y 1
      map_smul' := fun r x ↦ by
        change (r * x) ⊗ₜ[A] (1 : A ⧸ J) = r • (x ⊗ₜ[A] (1 : A ⧸ J))
        simp [TensorProduct.smul_tmul'] }
  have hker : J.map (algebraMap A B) ≤ LinearMap.ker g := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, LinearMap.mem_ker]
    change (algebraMap A B a) ⊗ₜ[A] (1 : A ⧸ J) = 0
    have ha0 : a • (1 : A ⧸ J) = 0 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ha0, tmul_zero]
  let f : (B ⧸ J.map (algebraMap A B)) →ₗ[B] B ⊗[A] (A ⧸ J) :=
    Submodule.liftQ (J.map (algebraMap A B)) g hker
  let bil : B →ₗ[A] (A ⧸ J) →ₗ[A] (B ⧸ J.map (algebraMap A B)) :=
    { toFun := fun b ↦ Submodule.liftQ J
        { toFun := fun a ↦ Ideal.Quotient.mk (J.map (algebraMap A B)) (b * algebraMap A B a)
          map_add' := fun x y ↦ by rw [map_add, mul_add, map_add]
          map_smul' := fun r x ↦ by
            change Ideal.Quotient.mk _ (b * algebraMap A B (r * x)) =
              r • Ideal.Quotient.mk _ (b * algebraMap A B x)
            have h1 : b * algebraMap A B (r * x) = algebraMap A B r * (b * algebraMap A B x) := by
              rw [map_mul]; ring
            rw [h1, map_mul, Algebra.smul_def]
            rfl }
        (fun a ha ↦ by
          rw [LinearMap.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem _ ha)))
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk _ ((b₁ + b₂) * algebraMap A B a) =
          Ideal.Quotient.mk _ (b₁ * algebraMap A B a) +
            Ideal.Quotient.mk _ (b₂ * algebraMap A B a)
        rw [add_mul, map_add]
      map_smul' := fun r b ↦ LinearMap.ext fun q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk (J.map (algebraMap A B)) ((r • b) * algebraMap A B a) =
          r • Ideal.Quotient.mk (J.map (algebraMap A B)) (b * algebraMap A B a)
        have h1 : (r • b) * algebraMap A B a = algebraMap A B r * (b * algebraMap A B a) := by
          rw [Algebra.smul_def r b, mul_assoc]
        rw [h1, map_mul,
          Algebra.smul_def r (Ideal.Quotient.mk (J.map (algebraMap A B)) (b * algebraMap A B a))]
        rfl }
  let fInv : B ⊗[A] (A ⧸ J) → B ⧸ J.map (algebraMap A B) := TensorProduct.lift bil
  have hleft : Function.LeftInverse fInv f := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : (1 : A ⧸ J) = Ideal.Quotient.mk J 1 := rfl
    change fInv (b ⊗ₜ[A] (1 : A ⧸ J)) = Ideal.Quotient.mk (J.map (algebraMap A B)) b
    rw [h1]
    dsimp only [fInv, bil]
    rw [TensorProduct.lift.tmul]
    change Ideal.Quotient.mk (J.map (algebraMap A B)) (b * algebraMap A B 1) =
      Ideal.Quotient.mk (J.map (algebraMap A B)) b
    rw [map_one, mul_one]
  have hright : Function.RightInverse fInv f := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul b q =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h1 : fInv (b ⊗ₜ[A] Ideal.Quotient.mk J a) =
          Ideal.Quotient.mk (J.map (algebraMap A B)) (b * algebraMap A B a) := by
        dsimp only [fInv, bil]
        rw [TensorProduct.lift.tmul]
        rfl
      rw [h1]
      change (b * algebraMap A B a) ⊗ₜ[A] (1 : A ⧸ J) = b ⊗ₜ[A] Ideal.Quotient.mk J a
      rw [Algebra.algebraMap_eq_smul_one, mul_comm b (a • 1), smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
    | add u v hu hv =>
      have hadd : fInv (u + v) = fInv u + fInv v := map_add (TensorProduct.lift bil) u v
      rw [hadd, map_add, hu, hv]
  exact LinearEquiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- For a Noetherian ring `B` and a reduced quotient `B ⧸ J`, the associated primes of `B ⧸ J` as a
`B`-module coincide with the minimal primes over `J`. -/
private theorem associatedPrimes_quotient_eq_minimalPrimes {B : Type*} [CommRing B]
    [IsNoetherianRing B] (J : Ideal B) [IsReduced (B ⧸ J)] :
    associatedPrimes B (B ⧸ J) = J.minimalPrimes := by
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hP
    obtain ⟨_, f, hf⟩ := hP
    have hJP : J ≤ P := by
      intro b hb
      have h0 : f (Ideal.Quotient.mk P b) = 0 := by
        have h1 : Ideal.Quotient.mk P b = b • (1 : B ⧸ P) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
        rw [h1, map_smul]
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f 1)
        rw [← hy, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right y hb)
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hf (h0.trans (map_zero f).symm))
    let Pbar : Ideal (B ⧸ J) := P.map (Ideal.Quotient.mk J)
    have hPbar : Pbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJP
    let e : ((B ⧸ J) ⧸ Pbar) ≃+* (B ⧸ P) := DoubleQuot.quotQuotEquivQuotOfLE hJP
    let fbar : ((B ⧸ J) ⧸ Pbar) →ₗ[B ⧸ J] B ⧸ J :=
      { toFun := fun x ↦ f (e x)
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
          change f (e (Ideal.Quotient.mk Pbar (Ideal.Quotient.mk J b) * x)) = b • f (e x)
          rw [map_mul]
          have heb : e (Ideal.Quotient.mk Pbar (Ideal.Quotient.mk J b)) = Ideal.Quotient.mk P b :=
            rfl
          rw [heb, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def, map_smul] }
    have hfbar : Function.Injective fbar := hf.comp e.injective
    have hPbar_ass : IsAssociatedPrime Pbar (B ⧸ J) :=
      (isAssociatedPrime_iff_exists_injective_linearMap Pbar (B ⧸ J)).mpr ⟨hPbar, fbar, hfbar⟩
    have hPbar_min : Pbar ∈ minimalPrimes (B ⧸ J) := hPbar_ass.mem_minimalPrimes_of_isReduced
    have hsup := Ideal.mem_minimalPrimes_sup (I := J) (J := ⊥) hJP (by
      simpa [Pbar] using hPbar_min)
    rwa [sup_bot_eq] at hsup
  · have : P.IsPrime := hP.isPrime
    have hJP : J ≤ P := hP.le
    let Pbar : Ideal (B ⧸ J) := P.map (Ideal.Quotient.mk J)
    have hPbar_min : Pbar ∈ minimalPrimes (B ⧸ J) := by
      refine ⟨⟨Ideal.isPrime_map_quotientMk_of_isPrime hJP, bot_le⟩, fun Qbar ⟨hQbar, _⟩ hle ↦ ?_⟩
      let Q : Ideal B := Qbar.comap (Ideal.Quotient.mk J)
      have hJQ : J ≤ Q := fun b hb ↦ by
        simp [Q, Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      have hQP : Q ≤ P := by
        have := Ideal.comap_mono (f := Ideal.Quotient.mk J) hle
        rwa [Ideal.comap_map_quotientMk, sup_of_le_right hJP] at this
      have hPQ : P ≤ Q := hP.2 ⟨Ideal.IsPrime.comap _, hJQ⟩ hQP
      have hmap : Q.map (Ideal.Quotient.mk J) = Qbar :=
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Qbar
      rw [← hmap]
      exact Ideal.map_mono hPQ
    have hS1 : Module.SatisfiesSerreS 1 (B ⧸ J) (B ⧸ J) :=
      (TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mp inferInstance).2
    have hPbar_ass : Pbar ∈ associatedPrimes (B ⧸ J) (B ⧸ J) := by
      rw [associatedPrimes_eq_minimalPrimes_of_satisfiesSerreS_one hS1]
      exact hPbar_min
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hPbar_ass
    obtain ⟨_, fbar, hfbar⟩ := hPbar_ass
    let e : (B ⧸ P) ≃+* ((B ⧸ J) ⧸ Pbar) := (DoubleQuot.quotQuotEquivQuotOfLE hJP).symm
    let f : (B ⧸ P) →ₗ[B] (B ⧸ J) :=
      { toFun := fun x ↦ fbar (e x)
        map_add' := fun x y ↦ by simp
        map_smul' := fun b x ↦ by
          change fbar (e (Ideal.Quotient.mk P b * x)) = b • fbar (e x)
          rw [map_mul]
          have heb : e (Ideal.Quotient.mk P b) = Ideal.Quotient.mk Pbar (Ideal.Quotient.mk J b) :=
            rfl
          rw [heb, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def, map_smul]
          rfl }
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap]
    exact ⟨‹_›, f, hfbar.comp e.injective⟩

/-- Associated primes of a Noetherian flat algebra `B` over a Noetherian ring `A` decompose over
the associated primes of `A` (Matsumura, *Commutative Ring Theory*, Theorem 23.2(ii)). -/
theorem associatedPrimes_flat_eq_biUnion {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] :
    associatedPrimes B B =
      ⋃ p ∈ associatedPrimes A A, associatedPrimes B (B ⧸ p.map (algebraMap A B)) := by
  ext P
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hP ↦ ?_, fun ⟨p, hp, hP⟩ ↦ ?_⟩
  · have : P.IsPrime := hP.isPrime
    let p : Ideal A := P.comap (algebraMap A B)
    have : p.IsPrime := Ideal.comap_isPrime _ _
    have : P.LiesOver p := ⟨rfl⟩
    let := Localization.AtPrime.algebraOfLiesOver p P
    have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact Localization.isLocalHom_localRingHom p P (algebraMap A B) rfl
    have hflat_loc : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) := by
      have hflat_ABp : Module.Flat A (Localization.AtPrime P) :=
        Module.Flat.trans A B (Localization.AtPrime P)
      exact (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
        (Localization.AtPrime P)).mpr hflat_ABp
    have hmaxP_ass : maximalIdeal (Localization.AtPrime P) ∈
        associatedPrimes (Localization.AtPrime P) (Localization.AtPrime P) := by
      have h1 := (TauCeti.maximalIdeal_mem_associatedPrimes_localizedModule_iff (M := B)).mpr hP
      let e : LocalizedModule P.primeCompl B ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
        (IsLocalizedModule.linearEquiv P.primeCompl
          (LocalizedModule.mkLinearMap P.primeCompl B)
          (Algebra.linearMap B (Localization.AtPrime P))).extendScalarsOfIsLocalization
            P.primeCompl (Localization.AtPrime P)
      rwa [LinearEquiv.AssociatedPrimes.eq e] at h1
    have hdepthP : IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) = 0 :=
      IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mpr hmaxP_ass
    have hdepth_add := IsLocalRing.depth_eq_add_of_flat
      (R := Localization.AtPrime p) (S := Localization.AtPrime P)
    rw [hdepthP] at hdepth_add
    have hdepth_p : IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) = 0 :=
      (add_eq_zero.mp hdepth_add.symm).1
    have hdepth_fib : IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P)
        (Localization.AtPrime P ⧸
          (maximalIdeal (Localization.AtPrime p)).map
            (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)))) = 0 :=
      (add_eq_zero.mp hdepth_add.symm).2
    have hp_ass : p ∈ associatedPrimes A A := by
      have hmaxp := IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mp hdepth_p
      let e : LocalizedModule p.primeCompl A ≃ₗ[Localization.AtPrime p] Localization.AtPrime p :=
        (IsLocalizedModule.linearEquiv p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl A)
          (Algebra.linearMap A (Localization.AtPrime p))).extendScalarsOfIsLocalization
            p.primeCompl (Localization.AtPrime p)
      rw [← LinearEquiv.AssociatedPrimes.eq e] at hmaxp
      exact (TauCeti.maximalIdeal_mem_associatedPrimes_localizedModule_iff (M := A)).mp hmaxp
    refine ⟨p, hp_ass, ?_⟩
    have hmax_fib := IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mp hdepth_fib
    have hmap_eq : (maximalIdeal (Localization.AtPrime p)).map
          (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) =
        (p.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P)) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq A (Localization.AtPrime p) (Localization.AtPrime P),
        ← IsScalarTower.algebraMap_eq A B (Localization.AtPrime P)]
    let e1 : (Localization.AtPrime P ⧸
          (maximalIdeal (Localization.AtPrime p)).map
            (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))) ≃ₗ[
          Localization.AtPrime P]
        (Localization.AtPrime P ⧸
          (p.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P))) :=
      Submodule.quotEquivOfEq _ _ hmap_eq
    let e2 : (Localization.AtPrime P ⧸
          (p.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P))) ≃ₗ[
          Localization.AtPrime P]
        Localization.AtPrime P ⊗[B] (B ⧸ p.map (algebraMap A B)) :=
      quotIdealMapLinearEquivTensor (p.map (algebraMap A B))
    let e3 : Localization.AtPrime P ⊗[B] (B ⧸ p.map (algebraMap A B)) ≃ₗ[
          Localization.AtPrime P]
        LocalizedModule P.primeCompl (B ⧸ p.map (algebraMap A B)) :=
      (IsLocalizedModule.linearEquiv P.primeCompl
        (TensorProduct.mk B (Localization.AtPrime P) (B ⧸ p.map (algebraMap A B)) 1)
        (LocalizedModule.mkLinearMap P.primeCompl
          (B ⧸ p.map (algebraMap A B)))).extendScalarsOfIsLocalization
        P.primeCompl (Localization.AtPrime P)
    rw [LinearEquiv.AssociatedPrimes.eq ((e1.trans e2).trans e3)] at hmax_fib
    exact (TauCeti.maximalIdeal_mem_associatedPrimes_localizedModule_iff
      (M := B ⧸ p.map (algebraMap A B))).mp hmax_fib
  · obtain ⟨_, f, hf⟩ :=
      (isAssociatedPrime_iff_exists_injective_linearMap p A).mp hp
    have hfB : Function.Injective (AlgebraTensorModule.lTensor B B f) :=
      Module.Flat.lTensor_preserves_injective_linearMap f hf
    let e1 : (B ⧸ p.map (algebraMap A B)) ≃ₗ[B] B ⊗[A] (A ⧸ p) :=
      quotIdealMapLinearEquivTensor p
    let e2 : B ⊗[A] A ≃ₗ[B] B := AlgebraTensorModule.rid A B B
    let g : (B ⧸ p.map (algebraMap A B)) →ₗ[B] B :=
      e2.toLinearMap.comp ((AlgebraTensorModule.lTensor B B f).comp e1.toLinearMap)
    have hg : Function.Injective g := e2.injective.comp (hfB.comp e1.injective)
    exact associatedPrimes.subset_of_injective hg hP

end FlatAssociatedPrimes

section CompletionReduced

/-- For any maximal ideal `M` of a commutative ring `R`, the canonical map
`R ⧸ M ^ n →+* Localization.AtPrime M ⧸ (maximalIdeal (Localization.AtPrime M)) ^ n` is
bijective for every `n : ℕ`. -/
private theorem localizationAtPrime_quotient_bijective {R : Type*} [CommRing R]
    (M : Ideal R) [M.IsMaximal] (n : ℕ) :
    Function.Bijective (Ideal.quotientMap
      (I := M ^ n) ((maximalIdeal (Localization.AtPrime M)) ^ n)
      (algebraMap R (Localization.AtPrime M))
      (by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.le_comap_map)) := by
  have hinv : ∀ s : R, s ∉ M → ∃ c : R, c * s - 1 ∈ M ^ n := fun s hs ↦ by
    obtain ⟨c₀, r, hr, hcr⟩ := ‹M.IsMaximal›.exists_inv hs
    let u : R := c₀ * ∑ k ∈ Finset.range n, r ^ k
    refine ⟨u, ?_⟩
    have hgeom : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
      have := geom_sum_mul r n
      linear_combination -this
    have h1r : 1 - r = c₀ * s := (eq_sub_of_add_eq hcr).symm
    have hus : u * s - 1 = -(r ^ n) := by
      have hprod : u * s = (1 - r) * ∑ k ∈ Finset.range n, r ^ k := by
        dsimp only [u]; rw [h1r]; ring
      rw [hprod, hgeom]; ring
    rw [hus]
    exact neg_mem (Ideal.pow_mem_pow hr n)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq,
      ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← map_sub] at hxy
    obtain ⟨⟨z, ⟨s, hs⟩⟩, hz⟩ :=
      (IsLocalization.mem_map_algebraMap_iff M.primeCompl (Localization.AtPrime M)).mp hxy
    have hsb : ∃ t : M.primeCompl, t.1 * (s * (a - b) - z.1) = 0 := by
      have : algebraMap R (Localization.AtPrime M) (s * (a - b) - z.1) = 0 := by
        rw [map_sub, map_mul, mul_comm, hz, sub_self]
      exact (IsLocalization.map_eq_zero_iff M.primeCompl _ _).mp this
    rcases hsb with ⟨⟨t, ht⟩, hts⟩
    have hts_not : t * s ∉ M := M.primeCompl.mul_mem ht hs
    have hmem_ts : (t * s) * (a - b) ∈ M ^ n := by
      have h1 : (t * s) * (a - b) = t * z.1 :=
        sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hts)
      rw [h1]
      exact Ideal.mul_mem_left _ t z.2
    obtain ⟨c, hc⟩ := hinv (t * s) hts_not
    have hab : a - b = c * ((t * s) * (a - b)) - (c * (t * s) - 1) * (a - b) := by ring
    rw [Ideal.Quotient.eq, hab]
    exact sub_mem (Ideal.mul_mem_left _ c hmem_ts) (Ideal.mul_mem_right (a - b) _ hc)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, ⟨s, hs⟩⟩, hbx⟩ := IsLocalization.surj M.primeCompl x
    obtain ⟨c, hc⟩ := hinv s hs
    refine ⟨Ideal.Quotient.mk (M ^ n) (c * b), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq,
      ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime M) (⟨s, hs⟩ : M.primeCompl)
    have h1 : (u : Localization.AtPrime M) *
        (algebraMap R (Localization.AtPrime M) (c * b) - x) =
        algebraMap R (Localization.AtPrime M) ((c * s - 1) * b) := by
      rw [mul_sub, hu, ← map_mul, mul_comm (algebraMap R (Localization.AtPrime M) s) x,
        hbx, ← map_sub]
      congr 1; ring
    have hdiff : algebraMap R (Localization.AtPrime M) (c * b) - x =
        (u⁻¹ : (Localization.AtPrime M)ˣ) *
          algebraMap R (Localization.AtPrime M) ((c * s - 1) * b) := by
      rw [← h1, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hdiff]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.mul_mem_right b _ hc))

/-- The `J`-adic completion of a reduced `G`-ring `B` along any ideal `J` is reduced. -/
theorem isReduced_adicCompletion_of_isGRing {B : Type*} [CommRing B]
    [TauCeti.Excellence.IsGRing B] [IsReduced B] (J : Ideal B) :
    IsReduced (AdicCompletion J B) := by
  let Bhat := AdicCompletion J B
  refine ⟨fun x hx ↦ ?_⟩
  by_contra hx0
  let ann : Ideal Bhat := (Submodule.span Bhat {x}).annihilator
  have hann_ne_top : ann ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_annihilator_span_singleton, one_smul]
    exact hx0
  obtain ⟨M, hM, hannM⟩ := Ideal.exists_le_maximal ann hann_ne_top
  let m : Ideal B := M.under B
  have : m.IsMaximal := AdicCompletion.isMaximal_under_of_isMaximal M
  have hJm : J ≤ m := AdicCompletion.le_under_of_isMaximal M
  have hMm : M = m.map (algebraMap B Bhat) := AdicCompletion.eq_map_under_of_isMaximal M
  let Bm := Localization.AtPrime m
  let BM := Localization.AtPrime M
  let φ : Bm →+* BM := Localization.localRingHom m M (algebraMap B Bhat) rfl
  let : Algebra Bm BM := φ.toAlgebra
  have hmax_le : maximalIdeal Bm ≤ (maximalIdeal BM).comap (Algebra.ofId Bm BM).toRingHom := by
    rw [← Ideal.map_le_iff_le_comap]
    change (maximalIdeal Bm).map φ ≤ maximalIdeal BM
    exact (AdicCompletion.map_maximalIdeal_localization_atMaximal M).le
  have hφ_bij : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      (I := maximalIdeal Bm ^ n) (maximalIdeal BM ^ n)
      (Algebra.ofId Bm BM).toRingHom
      ((Ideal.pow_right_mono hmax_le n).trans (Ideal.le_comap_pow _ n))) := fun n ↦ by
    have hmn_le : m ^ n ≤ (M ^ n).comap (algebraMap B Bhat) := by
      have hMn : M ^ n = (m ^ n).map (algebraMap B Bhat) := by
        rw [hMm, ← Ideal.map_pow]
      rw [hMn]
      exact Ideal.le_comap_map
    let f_B : B ⧸ m ^ n →+* Bm ⧸ maximalIdeal Bm ^ n :=
      Ideal.quotientMap (maximalIdeal Bm ^ n) (algebraMap B Bm)
        (by
          rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
          exact Ideal.le_comap_map)
    let f_Bhat : Bhat ⧸ M ^ n →+* BM ⧸ maximalIdeal BM ^ n :=
      Ideal.quotientMap (maximalIdeal BM ^ n) (algebraMap Bhat BM)
        (by
          rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
          exact Ideal.le_comap_map)
    let f_top : B ⧸ m ^ n →+* Bhat ⧸ M ^ n :=
      Ideal.quotientMap (M ^ n) (algebraMap B Bhat) hmn_le
    let f_bot : Bm ⧸ maximalIdeal Bm ^ n →+* BM ⧸ maximalIdeal BM ^ n :=
      Ideal.quotientMap (maximalIdeal BM ^ n) (Algebra.ofId Bm BM).toRingHom
        ((Ideal.pow_right_mono hmax_le n).trans (Ideal.le_comap_pow _ n))
    have hcomm : f_bot.comp f_B = f_Bhat.comp f_top := by
      ext b
      change Ideal.Quotient.mk (maximalIdeal BM ^ n) (φ (algebraMap B Bm b)) =
        Ideal.Quotient.mk (maximalIdeal BM ^ n) (algebraMap Bhat BM (algebraMap B Bhat b))
      rw [Localization.localRingHom_to_map]
    have htop_bij : Function.Bijective f_top := by
      have hJfg : J.FG := J.fg_of_isNoetherianRing
      let qJ : (Bhat ⧸ (J ^ n).map (algebraMap B Bhat)) ≃ₐ[B] (B ⧸ J ^ n) :=
        AdicCompletion.quotientMapPowAlgEquiv hJfg n
      have hJle : (J ^ n).map (algebraMap B Bhat) ≤ M ^ n := by
        rw [hMm, ← Ideal.map_pow]
        exact Ideal.map_mono (Ideal.pow_right_mono hJm n)
      refine ⟨Ideal.quotientMap_injective' fun b hb ↦ ?_, fun z ↦ ?_⟩
      · let ψ : Bhat →+* B ⧸ m ^ n :=
          (Ideal.Quotient.factor (Ideal.pow_right_mono hJm n)).comp
            (qJ.toRingHom.comp (Ideal.Quotient.mk ((J ^ n).map (algebraMap B Bhat))))
        have hker_Mn : M ^ n ≤ RingHom.ker ψ := by
          rw [hMm, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
          intro r hr
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Ideal.Quotient.factor (Ideal.pow_right_mono hJm n)
            (qJ (Ideal.Quotient.mk _ (AdicCompletion.of J B r))) = 0
          rw [AdicCompletion.quotientMapPowAlgEquiv_mk, AdicCompletion.evalₐ_of,
            Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hr
        have hψb : ψ (algebraMap B Bhat b) = 0 := hker_Mn hb
        change Ideal.Quotient.factor (Ideal.pow_right_mono hJm n)
          (qJ (Ideal.Quotient.mk _ (AdicCompletion.of J B b))) = 0 at hψb
        rw [AdicCompletion.quotientMapPowAlgEquiv_mk, AdicCompletion.evalₐ_of,
          Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hψb
        exact hψb
      · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨b, hb⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hJfg n y
        refine ⟨Ideal.Quotient.mk (m ^ n) b, ?_⟩
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
        have hneg : -(y - algebraMap B Bhat b) ∈ M ^ n := neg_mem (hJle hb)
        simpa [neg_sub] using hneg
    have hRHS : Function.Bijective (f_Bhat.comp f_top) :=
      (localizationAtPrime_quotient_bijective M n).comp htop_bij
    rw [← hcomm, RingHom.coe_comp] at hRHS
    exact (Function.Bijective.of_comp_iff _ (localizationAtPrime_quotient_bijective m n)).mp hRHS
  let eCompl : AdicCompletion (maximalIdeal Bm) Bm ≃+* AdicCompletion (maximalIdeal BM) BM :=
    (AlgEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId Bm BM) hmax_le)
      (AdicCompletion.mapₐ_bijective (Algebra.ofId Bm BM) hmax_le hφ_bij)).toRingEquiv
  have : TauCeti.Excellence.IsGRing Bm := TauCeti.Excellence.IsGRing.of_isLocalization m.primeCompl
  have hred_Bm : IsReduced (AdicCompletion (maximalIdeal Bm) Bm) :=
    AdicCompletion.isReduced_maximalIdeal_iff.mpr inferInstance
  have hred_BM_hat : IsReduced (AdicCompletion (maximalIdeal BM) BM) :=
    isReduced_of_injective eCompl.symm eCompl.symm.injective
  have : Module.FaithfullyFlat BM (AdicCompletion (maximalIdeal BM) BM) :=
    AdicCompletion.faithfullyFlat_of_isLocalRing BM
  have hred_BM : IsReduced BM :=
    isReduced_of_injective (algebraMap BM (AdicCompletion (maximalIdeal BM) BM))
      (FaithfulSMul.algebraMap_injective BM (AdicCompletion (maximalIdeal BM) BM))
  have hx_BM : algebraMap Bhat BM x = 0 := (hx.map (algebraMap Bhat BM)).eq_zero
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl BM x).mp hx_BM
  have hs_ann : s ∈ ann := by
    rw [Submodule.mem_annihilator_span_singleton]
    exact hsx
  exact hs (hannM hs_ann)

/-- For an excellent ring `A` and a prime ideal `p`, the quotient
`AdicCompletion I A ⧸ p.map (algebraMap A (AdicCompletion I A))` is reduced. -/
theorem isReduced_adicCompletion_quotient_map {A : Type u} [CommRing A]
    [TauCeti.Excellence.IsExcellentRing A] (I p : Ideal A) [p.IsPrime] :
    IsReduced (AdicCompletion I A ⧸ p.map (algebraMap A (AdicCompletion I A))) := by
  let B := AdicCompletion I A
  let Jbar : Ideal (A ⧸ p) := I.map (Ideal.Quotient.mk p)
  have : Module.Finite A (A ⧸ p) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A p).toLinearMap Ideal.Quotient.mk_surjective
  have : TauCeti.Excellence.IsGRing (A ⧸ p) := TauCeti.Excellence.IsGRing.of_finite (R := A)
  have hred_C : IsReduced (AdicCompletion Jbar (A ⧸ p)) :=
    isReduced_adicCompletion_of_isGRing Jbar
  let φ : B →+* AdicCompletion Jbar (A ⧸ p) :=
    (AdicCompletion.mapₐ (Ideal.Quotient.mkₐ A p) Ideal.le_comap_map).toRingHom
  have hsmul_eq : ∀ n : ℕ, (I ^ n • (⊤ : Submodule A (A ⧸ p))) =
      (Jbar ^ n • (⊤ : Submodule (A ⧸ p) (A ⧸ p))).restrictScalars A := fun n ↦ by
    apply le_antisymm
    · refine Submodule.smul_le.mpr fun r hr q _ ↦ ?_
      rw [Submodule.restrictScalars_mem, ← Ideal.map_pow]
      have hqr : Ideal.Quotient.mk p r ∈ (I ^ n).map (Ideal.Quotient.mk p) :=
        Ideal.mem_map_of_mem _ hr
      have hsmul : r • q = Ideal.Quotient.mk p r • q := rfl
      rw [hsmul]
      exact Submodule.smul_mem_smul hqr trivial
    · intro x hx
      rw [Submodule.restrictScalars_mem, ← Ideal.map_pow] at hx
      refine Submodule.smul_induction_on hx (fun q hq u _ ↦ ?_) (fun u v hu hv ↦ add_mem hu hv)
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_smul]; exact add_mem ha hb)
        (fun r a _ ha ↦ ?_) hq
      · rcases hy with ⟨a, ha, rfl⟩
        have h1 : Ideal.Quotient.mk p a • u = a • u := rfl
        rw [h1]
        exact Submodule.smul_mem_smul ha trivial
      · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
        have h1 : (Ideal.Quotient.mk p c • a) • u = c • (a • u) := by
          change (Ideal.Quotient.mk p c * a) * u = c • (a * u)
          rw [mul_assoc]
          rfl
        rw [h1]
        exact Submodule.smul_mem _ c ha
  let qEq (n : ℕ) : ((A ⧸ p) ⧸ (I ^ n • (⊤ : Submodule A (A ⧸ p)))) ≃+
      ((A ⧸ p) ⧸ (Jbar ^ n • (⊤ : Submodule (A ⧸ p) (A ⧸ p)))) :=
    (Submodule.quotEquivOfEq _ _ (hsmul_eq n)).toAddEquiv
  let e1 : (B ⧸ p.map (algebraMap A B)) ≃ₗ[B] B ⊗[A] (A ⧸ p) :=
    quotIdealMapLinearEquivTensor p
  let e2 : B ⊗[A] (A ⧸ p) ≃ₗ[B] AdicCompletion I (A ⧸ p) :=
    AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I (A ⧸ p)
  let e3 : AdicCompletion I (A ⧸ p) ≃ AdicCompletion Jbar (A ⧸ p) :=
    { toFun := fun x ↦ ⟨fun n ↦ qEq n (x.val n), fun {m n} hmn ↦ by
        have hx := x.2 hmn
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
        have h1 : x.val m = Submodule.Quotient.mk a := by
          calc x.val m = AdicCompletion.transitionMap I (A ⧸ p) hmn (x.val n) := hx.symm
            _ = AdicCompletion.transitionMap I (A ⧸ p) hmn (Submodule.Quotient.mk a) :=
              congrArg _ ha.symm
            _ = Submodule.Quotient.mk a := rfl
        have hq1 : qEq n (x.val n) = qEq n (Submodule.Quotient.mk a) := congrArg (qEq n) ha.symm
        have hq2 : qEq m (x.val m) = qEq m (Submodule.Quotient.mk a) := congrArg (qEq m) h1
        dsimp only
        rw [hq1, hq2]
        rfl⟩
      invFun := fun y ↦ ⟨fun n ↦ (qEq n).symm (y.val n), fun {m n} hmn ↦ by
        have hy := y.2 hmn
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
        have h1 : y.val m = Submodule.Quotient.mk a := by
          calc y.val m = AdicCompletion.transitionMap Jbar (A ⧸ p) hmn (y.val n) := hy.symm
            _ = AdicCompletion.transitionMap Jbar (A ⧸ p) hmn (Submodule.Quotient.mk a) :=
              congrArg _ ha.symm
            _ = Submodule.Quotient.mk a := rfl
        have hq1 : (qEq n).symm (y.val n) = (qEq n).symm (Submodule.Quotient.mk a) :=
          congrArg (qEq n).symm ha.symm
        have hq2 : (qEq m).symm (y.val m) = (qEq m).symm (Submodule.Quotient.mk a) :=
          congrArg (qEq m).symm h1
        dsimp only
        rw [hq1, hq2]
        rfl⟩
      left_inv := fun x ↦ by
        ext n
        exact (qEq n).symm_apply_apply (x.val n)
      right_inv := fun y ↦ by
        ext n
        exact (qEq n).apply_symm_apply (y.val n) }
  let eTot : (B ⧸ p.map (algebraMap A B)) ≃ AdicCompletion Jbar (A ⧸ p) :=
    (e1.toEquiv.trans e2.toEquiv).trans e3
  have heTot_mk : ∀ b : B,
      eTot (Ideal.Quotient.mk (p.map (algebraMap A B)) b) = φ b := fun b ↦ by
    refine AdicCompletion.ext_evalₐ fun n ↦ ?_
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n b)
    have hb_val : b.val n = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal A) r := by
      have hev : AdicCompletion.eval I A n b = b.val n := rfl
      have hleI : I ^ n ≤ I ^ n • ⊤ := le_of_eq (by ext; simp)
      rw [← hev, ← AdicCompletion.factor_evalₐ_eq_eval I b hleI, ← hr]
      rfl
    have h_ot_val : (AdicCompletion.ofTensorProduct I (A ⧸ p) (b ⊗ₜ[A] (1 : A ⧸ p))).val n =
        Submodule.Quotient.mk (Ideal.Quotient.mk p r) := by
      rw [AdicCompletion.ofTensorProduct_tmul]
      change b.val n • Submodule.Quotient.mk (1 : A ⧸ p) =
        Submodule.Quotient.mk (Ideal.Quotient.mk p r)
      rw [hb_val]
      change Submodule.Quotient.mk (Ideal.Quotient.mk p r * 1) =
        Submodule.Quotient.mk (Ideal.Quotient.mk p r)
      rw [mul_one]
    have h_etot_val : (eTot (Ideal.Quotient.mk (p.map (algebraMap A B)) b)).val n =
        Submodule.Quotient.mk (Ideal.Quotient.mk p r) := by
      change qEq n ((AdicCompletion.ofTensorProduct I (A ⧸ p) (b ⊗ₜ[A] (1 : A ⧸ p))).val n) = _
      rw [h_ot_val]
      rfl
    have hle : (Jbar ^ n • (⊤ : Submodule (A ⧸ p) (A ⧸ p))) ≤ Jbar ^ n := by
      intro x hx
      simpa using hx
    have hevφ : AdicCompletion.evalₐ Jbar n (φ b) =
        AdicCompletion.evalₐ (Ideal.map (Ideal.Quotient.mkₐ A p) I) n
          (AdicCompletion.mapₐ (Ideal.Quotient.mkₐ A p) Ideal.le_comap_map b) := rfl
    rw [← AdicCompletion.factor_eval_eq_evalₐ Jbar _ hle, hevφ, AdicCompletion.evalₐ_mapₐ, ← hr]
    change Submodule.factor hle ((eTot (Ideal.Quotient.mk (p.map (algebraMap A B)) b)).val n) =
      Ideal.quotientMap (Ideal.map (Ideal.Quotient.mkₐ A p) I ^ n)
        (Ideal.Quotient.mkₐ A p).toRingHom _ (Ideal.Quotient.mk (I ^ n) r)
    rw [h_etot_val, Ideal.quotientMap_mk]
    rfl
  refine ⟨fun z ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_pow] at hk
  apply eTot.injective
  have he0 : eTot 0 = 0 := by
    have h0 : (0 : B ⧸ p.map (algebraMap A B)) = Ideal.Quotient.mk (p.map (algebraMap A B)) 0 := rfl
    rw [h0, heTot_mk, map_zero]
  rw [he0, heTot_mk]
  have hk' : (φ b) ^ k = 0 := by
    rw [← map_pow, ← heTot_mk, hk, he0]
  exact IsNilpotent.eq_zero ⟨k, hk'⟩

/-- If `p` and `I` are comaximal in a Noetherian ring `A`, then `p.map (algebraMap A
(AdicCompletion I A)) = ⊤` and its set of minimal primes is empty. -/
private theorem minimalPrimes_map_eq_empty_of_sup_eq_top {A : Type*} [CommRing A]
    [IsNoetherianRing A] {I p : Ideal A} (hsup : p ⊔ I = ⊤) :
    (p.map (algebraMap A (AdicCompletion I A))).minimalPrimes = ∅ := by
  let B := AdicCompletion I A
  have h1 : (1 : A) ∈ p ⊔ I := (Ideal.eq_top_iff_one _).mp hsup
  obtain ⟨a, ha, x, hx, hax⟩ := Submodule.mem_sup.mp h1
  have : IsAdicComplete (I.map (algebraMap A B)) B :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have hx_jac : algebraMap A B x ∈ Ring.jacobson B :=
    (IsAdicComplete.le_jacobson (I := I.map (algebraMap A B)) (R := B))
      (Ideal.mem_map_of_mem _ hx)
  have hu : IsUnit (algebraMap A B a) := by
    have ha_eq : algebraMap A B a = algebraMap A B x * (-1) + 1 := by
      have : a = x * (-1) + 1 := by linear_combination hax
      rw [this, map_add, map_mul, map_neg, map_one]
    rw [ha_eq]
    exact Ring.mem_jacobson_iff.mp hx_jac (-1)
  have htop : p.map (algebraMap A B) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hu
  rw [htop]
  exact Ideal.minimalPrimes_top

end CompletionReduced

section ExcellentCompletions

variable {A : Type u} [CommRing A] [TauCeti.Excellence.IsExcellentRing A]

/-- For an excellent ring `A` and any ideal `I`, the associated primes of `AdicCompletion I A`
are precisely the minimal primes over `p.map (algebraMap A (AdicCompletion I A))` as `p` ranges
over `associatedPrimes A A` with `p ⊔ I ≠ ⊤`. -/
theorem associatedPrimes_adicCompletion_eq (I : Ideal A) :
    associatedPrimes (AdicCompletion I A) (AdicCompletion I A) =
      ⋃ p ∈ {p ∈ associatedPrimes A A | p ⊔ I ≠ ⊤},
        (p.map (algebraMap A (AdicCompletion I A))).minimalPrimes := by
  let B := AdicCompletion I A
  have : Module.Flat A (AdicCompletion I A) := inferInstance
  rw [associatedPrimes_flat_eq_biUnion (A := A) (B := AdicCompletion I A)]
  ext P
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨p, hp, hP⟩ ↦ ?_, fun ⟨p, ⟨hp, _⟩, hP⟩ ↦ ?_⟩
  · have : p.IsPrime := hp.isPrime
    have : IsReduced (B ⧸ p.map (algebraMap A B)) := isReduced_adicCompletion_quotient_map I p
    rw [associatedPrimes_quotient_eq_minimalPrimes] at hP
    refine ⟨p, ⟨hp, fun hsup ↦ ?_⟩, hP⟩
    have hemp := minimalPrimes_map_eq_empty_of_sup_eq_top (I := I) hsup
    rw [hemp] at hP
    exact Set.notMem_empty P hP
  · have : p.IsPrime := hp.isPrime
    have : IsReduced (B ⧸ p.map (algebraMap A B)) := isReduced_adicCompletion_quotient_map I p
    refine ⟨p, hp, ?_⟩
    rwa [associatedPrimes_quotient_eq_minimalPrimes]

/-- **Theorem 4.1** of Goswami and Mesiti: let `R =
AdicCompletion I A` be the `I`-adic completion of an excellent ring `A` (assumed nonzero), and let
`E` be an ideal of `MvPolynomial Λ (AdicCompletion I A)`. Then `E` is an essential ideal if and
only if `E ≠ ⊥` and `E ⊓ Ideal.span {f} ≠ ⊥` for every nonzero polynomial `f` whose content
annihilator is a minimal prime over `p.map (algebraMap A (AdicCompletion I A))` for some
`p ∈ associatedPrimes A A` with `p ⊔ I ≠ ⊤`. -/
theorem isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes_map
    (I : Ideal A) [Nontrivial (AdicCompletion I A)]
    {Λ : Type*} (E : Ideal (MvPolynomial Λ (AdicCompletion I A))) :
    TauCeti.IsEssential (E : Submodule _ _) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ (AdicCompletion I A), f ≠ 0 →
        (∃ p ∈ associatedPrimes A A, p ⊔ I ≠ ⊤ ∧
          f.contentIdeal.annihilator ∈
            (p.map (algebraMap A (AdicCompletion I A))).minimalPrimes) →
        E ⊓ Ideal.span {f} ≠ ⊥ := by
  rw [isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes E,
    associatedPrimes_adicCompletion_eq I]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, and_assoc]

end ExcellentCompletions

end Papers.arxiv_2608_14411
