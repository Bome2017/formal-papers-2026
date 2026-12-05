module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ENat.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.NoetherNormalization
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularElement
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Affine Bézout Bound for Complete Intersections

Self-contained `Mathlib` + `TauCeti` proof of the exact affine Bézout bound
`Papers.arxiv_2608_28311.card_minimalPrimes_le_bezout` used by the Dolan–Goddard solution count
bound in `Papers/arxiv_2608_28311/MobiusSymmetry.lean`.

Using `TauCeti.finrank_homogeneousSubmodule_eq_multichoose`, `Ideal.homogenization`,
`TauCeti.GradedAlgebra.finrank_quotientPiece_span_singleton_add`, and
`Algebra.Presentation.ringKrullDim_quotient_of_mem_minimalPrimes`, the number of minimal primes of
a complete intersection of degrees `δ 0, …, δ (t - 1)` in `Localization.Away u` is at most
`∏ j, δ j`.
-/

public section

namespace Papers.arxiv_2608_28311

open MvPolynomial TauCeti.GradedAlgebra
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

section Bezout

universe u

variable {k : Type u} [Field k]

private theorem finrank_homogeneousSubmodule (m n : ℕ) :
    Module.finrank k (homogeneousSubmodule (Fin (m + 1)) k n) = (n + m).choose m := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    show m + 1 + n - 1 = n + m by omega, Nat.choose_symm_add]

private theorem finrank_quotientPiece_prime_ge {M m : ℕ}
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) [P.toIdeal.IsPrime]
    (hdim : ((m + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ P.toIdeal))
    (n : ℕ) :
    (n + m).choose m ≤
      Module.finrank k (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) P.toIdeal n) := by
  classical
  let S := MvPolynomial (Fin (M + 1)) k ⧸ P.toIdeal
  have _ : IsDomain S := Ideal.Quotient.isDomain P.toIdeal
  have _ : Algebra.FiniteType k S := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k P.toIdeal) Ideal.Quotient.mk_surjective
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg k S
  let _ : Algebra (MvPolynomial (Fin s) k) S := g.toRingHom.toAlgebra
  have _ : FaithfulSMul (MvPolynomial (Fin s) k) S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg_inj
  have _ : Algebra.IsIntegral (MvPolynomial (Fin s) k) S := ⟨hg_int⟩
  have hm_le_s : m + 1 ≤ s := by
    have hdim_eq : ringKrullDim S = s := by
      rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := MvPolynomial (Fin s) k),
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    rw [hdim_eq] at hdim
    exact_mod_cast hdim
  have hg_tb : IsTranscendenceBasis k (fun i : Fin s ↦ g (X i)) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_injective_aeval.mpr (by
      have heq : aeval (fun i : Fin s ↦ g (X i)) = g := by
        apply MvPolynomial.algHom_ext; intro i; simp
      rw [heq]; exact hg_inj), ?_⟩
    have hadj : Algebra.adjoin k (Set.range fun i : Fin s ↦ g (X i)) = g.range := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨X i, rfl⟩
      · rintro _ ⟨p, rfl⟩
        induction p using MvPolynomial.induction_on with
        | C c =>
          change g (C c) ∈ _
          rw [algHom_C]
          exact Subalgebra.algebraMap_mem _ c
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | mul_X a j ha =>
          rw [map_mul]
          exact mul_mem ha (Algebra.subset_adjoin ⟨j, rfl⟩)
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp_monic, hp_eval⟩ :=
      Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) x
    let eAdj : g.range ≃ₐ[k] Algebra.adjoin k (Set.range fun i : Fin s ↦ g (X i)) :=
      Subalgebra.equivOfEq _ _ hadj.symm
    let toAdj : MvPolynomial (Fin s) k →+*
        Algebra.adjoin k (Set.range fun i : Fin s ↦ g (X i)) :=
      eAdj.toRingHom.comp (AlgHom.rangeRestrict g).toRingHom
    refine ⟨p.map toAdj, ?_, ?_⟩
    · intro h0
      have hlead := congrArg Polynomial.leadingCoeff h0
      rw [Polynomial.leadingCoeff_zero] at hlead
      have hm1 : (p.map toAdj).Monic := hp_monic.map toAdj
      exact one_ne_zero (hm1.leadingCoeff.symm.trans hlead)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp :
          (algebraMap (Algebra.adjoin k (Set.range fun i : Fin s ↦ g (X i))) S).comp toAdj =
            g.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [toAdj, eAdj]
        · intro r; simp [toAdj, eAdj]
      rw [hcomp]
      simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp_eval
  let gens : Set S := Set.range fun i : Fin (M + 1) ↦ Ideal.Quotient.mk P.toIdeal (X i)
  have hgens_top : Algebra.adjoin k gens = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    suffices ∀ q : MvPolynomial (Fin (M + 1)) k,
        Ideal.Quotient.mk P.toIdeal q ∈ Algebra.adjoin k gens from this p
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      change algebraMap k S c ∈ _
      exact Subalgebra.algebraMap_mem _ c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
  have _ : Algebra.IsAlgebraic (Algebra.adjoin k gens) S := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ Algebra.adjoin k gens := hgens_top.symm ▸ trivial
    exact ⟨Polynomial.X - Polynomial.C ⟨x, hx⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  obtain ⟨t, ht_sub, ht_tb⟩ := exists_isTranscendenceBasis_subset (R := k) (A := S) gens
  have ht_card : Cardinal.lift.{u} (Cardinal.mk (Fin s)) = Cardinal.lift.{0} (Cardinal.mk t) :=
    hg_tb.lift_cardinalMk_eq ht_tb
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  have _ : Finite t := ht_fin.to_subtype
  let _ : Fintype t := Fintype.ofFinite t
  have hts : Nat.card t = s := by
    have h1 : Cardinal.lift.{u} (s : Cardinal.{0}) =
        Cardinal.lift.{0} (Nat.card t : Cardinal.{u}) := by
      simpa [Cardinal.mk_fintype, Nat.card_eq_fintype_card] using ht_card
    have h2 : (s : Cardinal.{u}) = (Nat.card t : Cardinal.{u}) := by simpa using h1
    exact (Nat.cast_inj (R := Cardinal.{u})).mp h2.symm
  let e_t : Fin s ≃ t := (Finite.equivFinOfCardEq hts).symm
  let pick : Fin (m + 1) → Fin (M + 1) := fun j ↦
    (ht_sub (e_t ⟨j.1, by omega⟩).2).choose
  have hpick : ∀ j : Fin (m + 1),
      Ideal.Quotient.mk P.toIdeal (X (pick j)) = (e_t ⟨j.1, by omega⟩ : S) := fun j ↦
    (ht_sub (e_t ⟨j.1, by omega⟩).2).choose_spec
  have hind : AlgebraicIndependent k (fun j : Fin (m + 1) ↦
      Ideal.Quotient.mk P.toIdeal (X (pick j))) := by
    have hfn : (fun j : Fin (m + 1) ↦ Ideal.Quotient.mk P.toIdeal (X (pick j))) =
        ((↑) : t → S) ∘ (fun j : Fin (m + 1) ↦ e_t ⟨j.1, by omega⟩) :=
      funext hpick
    rw [hfn]
    refine AlgebraicIndependent.comp ht_tb.1 (fun j : Fin (m + 1) ↦ e_t ⟨j.1, by omega⟩)
      fun j₁ j₂ h ↦ ?_
    have h1 := e_t.injective h
    exact Fin.ext (congrArg (Fin.val (n := s)) h1)
  let φ : MvPolynomial (Fin (m + 1)) k →ₐ[k] S :=
    aeval (fun j ↦ Ideal.Quotient.mk P.toIdeal (X (pick j)))
  have hφ_inj : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hind
  let φ_n : homogeneousSubmodule (Fin (m + 1)) k n →ₗ[k]
      quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) P.toIdeal n :=
    (φ.toLinearMap.domRestrict (homogeneousSubmodule (Fin (m + 1)) k n)).codRestrict _ fun p ↦ by
      have hcomm : φ p.1 = Ideal.Quotient.mk P.toIdeal (rename pick p.1) := by
        have h : φ = (Ideal.Quotient.mkₐ k P.toIdeal).comp (rename pick) := by
          ext j; simp [φ]
        exact AlgHom.congr_fun h p.1
      change φ p.1 ∈ _
      rw [hcomm]
      exact mk_mem_quotientPiece _ _
        (((mem_homogeneousSubmodule _ _).mp p.2).rename_isHomogeneous)
  have hφn_inj : Function.Injective φ_n := fun a b h ↦
    Subtype.ext (hφ_inj (congrArg Subtype.val h))
  have _ : Module.Finite k (homogeneousSubmodule (Fin (M + 1)) k n) :=
    TauCeti.homogeneousSubmodule_moduleFinite n
  have _ : Module.Finite k (homogeneousSubmodule (Fin (m + 1)) k n) :=
    TauCeti.homogeneousSubmodule_moduleFinite n
  rw [← finrank_homogeneousSubmodule (k := k) m n]
  exact LinearMap.finrank_le_finrank_of_injective hφn_inj

private theorem finrank_quotientPiece_biInf_ge {M m : ℕ}
    (S : Finset (HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)))
    (hprime : ∀ P ∈ S, P.toIdeal.IsPrime)
    (hincomp : ∀ P ∈ S, ∀ Q ∈ S, P.toIdeal ≤ Q.toIdeal → P = Q)
    (hdim : ∀ P ∈ S,
      ((m + 1 : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ P.toIdeal)) :
    ∃ A : ℕ, ∀ n : ℕ,
      S.card * (n + m).choose m ≤
        Module.finrank k (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k)
          (⨅ P ∈ S, P.toIdeal) (n + A)) := by
  classical
  have hiso : ∀ P ∈ S, ∃ (dP : ℕ) (uP : MvPolynomial (Fin (M + 1)) k),
      uP.IsHomogeneous dP ∧ uP ∉ P.toIdeal ∧ ∀ Q ∈ S, Q ≠ P → uP ∈ Q.toIdeal := by
    intro P hP
    have heach : ∀ Q ∈ S.erase P, ∃ (dQ : ℕ) (vQ : MvPolynomial (Fin (M + 1)) k),
        vQ.IsHomogeneous dQ ∧ vQ ∈ Q.toIdeal ∧ vQ ∉ P.toIdeal := by
      intro Q hQ
      obtain ⟨hQP, hQS⟩ := Finset.mem_erase.mp hQ
      have hnotle : ¬ Q.toIdeal ≤ P.toIdeal := fun hle ↦ hQP (hincomp Q hQS P hP hle)
      rw [IsConcreteLE.not_le_iff_exists] at hnotle
      obtain ⟨f, hfQ, hfP⟩ := hnotle
      have hex : ∃ d, homogeneousComponent d f ∉ P.toIdeal := by
        by_contra hall
        push Not at hall
        apply hfP
        rw [← sum_homogeneousComponent f]
        exact Ideal.sum_mem _ fun d _ ↦ hall d
      obtain ⟨d, hdP⟩ := hex
      exact ⟨d, homogeneousComponent d f, homogeneousComponent_isHomogeneous d f,
        homogeneousComponent_mem_of_mem Q.isHomogeneous hfQ d, hdP⟩
    choose dQ vQ hvQ_hom hvQ_Q hvQ_P using heach
    refine ⟨∑ Q ∈ (S.erase P).attach, dQ Q.1 Q.2,
      ∏ Q ∈ (S.erase P).attach, vQ Q.1 Q.2, ?_, ?_, ?_⟩
    · refine IsHomogeneous.prod _ _ _ fun Q _ ↦ hvQ_hom Q.1 Q.2
    · intro hmem
      obtain ⟨Q, _, hQmem⟩ := ((hprime P hP).prod_mem_iff).mp hmem
      exact hvQ_P Q.1 Q.2 hQmem
    · intro Q hQS hQP
      have hQmem : ⟨Q, Finset.mem_erase.mpr ⟨hQP, hQS⟩⟩ ∈ (S.erase P).attach :=
        Finset.mem_attach _ _
      rw [← Finset.mul_prod_erase _ _ hQmem]
      exact Ideal.mul_mem_right _ _ (hvQ_Q Q (Finset.mem_erase.mpr ⟨hQP, hQS⟩))
  choose dP uP huP_hom huP_notP huP_Q using hiso
  let A := S.attach.sup fun P ↦ dP P.1 P.2
  refine ⟨A, fun n ↦ ?_⟩
  let J := ⨅ P ∈ S, P.toIdeal
  have hnot_all : ∀ P : {P // P ∈ S}, ∃ i : Fin (M + 1), X i ∉ P.1.toIdeal := fun P ↦ by
    by_contra hall
    push Not at hall
    have hle_irr : idealOfVars (Fin (M + 1)) k ≤ P.1.toIdeal := by
      rw [idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    have _ := hprime P.1 P.2
    have hker_cc : RingHom.ker (constantCoeff (R := k) (σ := Fin (M + 1))) =
        idealOfVars (Fin (M + 1)) k := by
      apply le_antisymm
      · intro f hf
        have hsub : ∀ q : MvPolynomial (Fin (M + 1)) k,
            q - C (constantCoeff q) ∈ idealOfVars (Fin (M + 1)) k := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb =>
            have h := Ideal.add_mem _ ha hb
            convert h using 1
            simp only [map_add]; ring
          | mul_X a i _ =>
            simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have h0 : constantCoeff f = 0 := hf
        simpa [h0] using hsub f
      · rw [idealOfVars, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp [RingHom.mem_ker]
    have hmax : (idealOfVars (Fin (M + 1)) k).IsMaximal := by
      rw [← hker_cc]
      exact RingHom.ker_isMaximal_of_surjective _ (fun c ↦ ⟨C c, by simp⟩)
    have heq : idealOfVars (Fin (M + 1)) k = P.1.toIdeal :=
      hmax.eq_of_le (hprime P.1 P.2).ne_top hle_irr
    have _ : P.1.toIdeal.IsMaximal := heq ▸ hmax
    let _ : Field (MvPolynomial (Fin (M + 1)) k ⧸ P.1.toIdeal) :=
      Ideal.Quotient.field P.1.toIdeal
    have h0 := hdim P.1 P.2
    rw [ringKrullDim_eq_zero_of_field] at h0
    have hm0 : m + 1 ≤ 0 := by exact_mod_cast h0
    omega
  choose iP hiP using hnot_all
  let pad : ∀ P : {P // P ∈ S}, MvPolynomial (Fin (M + 1)) k := fun P ↦
    uP P.1 P.2 * X (iP P) ^ (A - dP P.1 P.2)
  have hpad_hom : ∀ P : {P // P ∈ S}, (pad P).IsHomogeneous A := fun P ↦ by
    have hle : dP P.1 P.2 ≤ A := Finset.le_sup (f := fun Q : {Q // Q ∈ S} ↦ dP Q.1 Q.2)
      (Finset.mem_attach _ P)
    have h := (huP_hom P.1 P.2).mul (isHomogeneous_X_pow (iP P) (A - dP P.1 P.2))
    rwa [Nat.add_sub_of_le hle] at h
  have hpad_notP : ∀ P : {P // P ∈ S}, pad P ∉ P.1.toIdeal := fun P ↦ by
    have _ := hprime P.1 P.2
    exact (hprime P.1 P.2).mul_notMem (huP_notP P.1 P.2)
      (fun hpow ↦ hiP P ((hprime P.1 P.2).mem_of_pow_mem _ hpow))
  have hpad_Q : ∀ (P : {P // P ∈ S}) (Q : {Q // Q ∈ S}), Q ≠ P → pad P ∈ Q.1.toIdeal :=
    fun P Q hQP ↦ Ideal.mul_mem_right _ _ (huP_Q P.1 P.2 Q.1 Q.2 (fun h ↦ hQP (Subtype.ext h)))
  let μ : ∀ P : {P // P ∈ S},
      (MvPolynomial (Fin (M + 1)) k ⧸ P.1.toIdeal) →ₗ[k]
        (MvPolynomial (Fin (M + 1)) k ⧸ J) := fun P ↦
    (Submodule.liftQ P.1.toIdeal
      ((Submodule.mkQ J).comp (LinearMap.mulLeft (MvPolynomial (Fin (M + 1)) k) (pad P)))
      (fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mulLeft_apply]
        dsimp only [J]
        rw [Ideal.mem_iInf]
        intro Q
        rw [Ideal.mem_iInf]
        intro hQ
        by_cases hQP : Q = P.1
        · subst hQP; exact Ideal.mul_mem_left _ _ hf
        · exact Ideal.mul_mem_right _ _
            (hpad_Q P ⟨Q, hQ⟩ (fun h ↦ hQP (congrArg Subtype.val h))))).restrictScalars k
  let μ_n : ∀ P : {P // P ∈ S},
      quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) P.1.toIdeal n →ₗ[k]
        quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) J (n + A) := fun P ↦
    ((μ P).domRestrict _).codRestrict _ fun x ↦ by
      obtain ⟨f, hf, hfx⟩ := (mem_quotientPiece_iff _ _).mp x.2
      dsimp only [LinearMap.domRestrict_apply]
      rw [← hfx]
      change Ideal.Quotient.mk J (pad P * f) ∈ _
      rw [add_comm n A]
      exact mk_mem_quotientPiece _ _ ((hpad_hom P).mul hf)
  let Φ : (∀ P : {P // P ∈ S},
      quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) P.1.toIdeal n) →ₗ[k]
      quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) J (n + A) :=
    ∑ P : {P // P ∈ S}, (μ_n P).comp (LinearMap.proj P)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext P
    have hvJ :
        (∑ Q : {Q // Q ∈ S}, (μ Q (v Q).1 : MvPolynomial (Fin (M + 1)) k ⧸ J)) = 0 := by
      have := congrArg Subtype.val hv
      simpa [Φ, μ_n] using this
    let projP : (MvPolynomial (Fin (M + 1)) k ⧸ J) →+*
        (MvPolynomial (Fin (M + 1)) k ⧸ P.1.toIdeal) :=
      Ideal.Quotient.factor (biInf_le (fun Q : HomogeneousIdeal _ ↦ Q.toIdeal) P.2)
    have hvP := congrArg projP hvJ
    rw [map_sum, map_zero] at hvP
    have hsingle : ∀ Q : {Q // Q ∈ S}, Q ≠ P → projP (μ Q (v Q).1) = 0 := fun Q hQP ↦ by
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (v Q).1
      rw [← hf]
      change Ideal.Quotient.mk P.1.toIdeal (pad Q * f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (hpad_Q Q P hQP.symm))
    rw [Finset.sum_eq_single P (fun Q _ hQP ↦ hsingle Q hQP) (by simp)] at hvP
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (v P).1
    rw [← hf] at hvP
    change Ideal.Quotient.mk P.1.toIdeal (pad P * f) = 0 at hvP
    rw [Ideal.Quotient.eq_zero_iff_mem] at hvP
    have hfP : f ∈ P.1.toIdeal := ((hprime P.1 P.2).mem_or_mem hvP).resolve_left (hpad_notP P)
    rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfP
  have _ : ∀ d, Module.Finite k (homogeneousSubmodule (Fin (M + 1)) k d) :=
    fun d ↦ TauCeti.homogeneousSubmodule_moduleFinite d
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi_fintype] at hle
  calc S.card * (n + m).choose m
      = ∑ _P : {P // P ∈ S}, (n + m).choose m := by simp
    _ ≤ ∑ P : {P // P ∈ S},
          Module.finrank k (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) P.1.toIdeal n) :=
        Finset.sum_le_sum fun P _ ↦ by
          have _ := hprime P.1 P.2
          exact finrank_quotientPiece_prime_ge P.1 (hdim P.1 P.2) n
    _ ≤ Module.finrank k (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) J (n + A)) := hle

private theorem homogeneousComponent_mul_eq_sum {σ : Type*} (d : ℕ)
    (F G : MvPolynomial σ k) :
    homogeneousComponent d (F * G) =
      ∑ a ∈ Finset.range (d + 1),
        homogeneousComponent a F * homogeneousComponent (d - a) G := by
  have hF : F = ∑ a ∈ Finset.range (F.totalDegree + d + 1), homogeneousComponent a F := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr
      (by simp only [Finset.mem_range] at hn; omega)) fun n _ hn ↦ ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  have hG : G = ∑ b ∈ Finset.range (G.totalDegree + d + 1), homogeneousComponent b G := by
    conv_lhs => rw [← sum_homogeneousComponent G]
    refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr
      (by simp only [Finset.mem_range] at hn; omega)) fun n _ hn ↦ ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  conv_lhs => rw [hF, hG, Finset.sum_mul]
  rw [map_sum]
  trans ∑ a ∈ Finset.range (F.totalDegree + d + 1),
      if a ≤ d then homogeneousComponent a F * homogeneousComponent (d - a) G else 0
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    by_cases had : a ≤ d
    · simp only [had, ↓reduceIte]
      rw [Finset.sum_eq_single (d - a)]
      · have hhom :
            (homogeneousComponent a F * homogeneousComponent (d - a) G).IsHomogeneous d := by
          have := (homogeneousComponent_isHomogeneous a F).mul
            (homogeneousComponent_isHomogeneous (d - a) G)
          rwa [Nat.add_sub_of_le had] at this
        exact homogeneousComponent_eq_self hhom
      · intro b _ hne
        have hhom := (homogeneousComponent_isHomogeneous a F).mul
          (homogeneousComponent_isHomogeneous b G)
        rw [homogeneousComponent_of_mem hhom]
        have hne' : d ≠ a + b := by omega
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [had, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hhom := (homogeneousComponent_isHomogeneous a F).mul
        (homogeneousComponent_isHomogeneous b G)
      rw [homogeneousComponent_of_mem hhom]
      have hne' : d ≠ a + b := by omega
      simp [hne']
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

private theorem isPrime_homogenization {M : ℕ} (i : Fin (M + 1))
    (P : Ideal (MvPolynomial (Fin M) k)) [hP : P.IsPrime] :
    (P.homogenization i).toIdeal.IsPrime := by
  classical
  refine ⟨fun htop ↦ ?_, fun {F G} hFG ↦ ?_⟩
  · have hmem : X i ∈ P.homogenization i := by
      rw [← HomogeneousIdeal.mem_iff, htop]
      trivial
    rw [Ideal.mem_homogenization_iff_of_isHomogeneous (isHomogeneous_X k i),
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same] at hmem
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr hmem)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hF, hG⟩ := hnot
    rw [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff] at hF hG
    push Not at hF hG
    let a := Nat.find hF
    let b := Nat.find hG
    have ha : TauCeti.dehomogenize i (homogeneousComponent a F) ∉ P := Nat.find_spec hF
    have hb : TauCeti.dehomogenize i (homogeneousComponent b G) ∉ P := Nat.find_spec hG
    have ha_min : ∀ c < a, TauCeti.dehomogenize i (homogeneousComponent c F) ∈ P := fun c hc ↦
      by_contra (Nat.find_min hF hc)
    have hb_min : ∀ e < b, TauCeti.dehomogenize i (homogeneousComponent e G) ∈ P := fun e he ↦
      by_contra (Nat.find_min hG he)
    have hsum : TauCeti.dehomogenize i (homogeneousComponent (a + b) (F * G)) ∈ P :=
      (Ideal.mem_homogenization_iff.mp hFG) (a + b)
    rw [homogeneousComponent_mul_eq_sum, map_sum] at hsum
    have hrest : ∑ c ∈ (Finset.range (a + b + 1)).erase a,
        TauCeti.dehomogenize i
          (homogeneousComponent c F * homogeneousComponent (a + b - c) G) ∈ P := by
      refine P.sum_mem fun c hc ↦ ?_
      rw [map_mul]
      have hne : c ≠ a := (Finset.mem_erase.mp hc).1
      have hc_lt : c < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hc).2
      by_cases hlt : c < a
      · exact P.mul_mem_right _ (ha_min c hlt)
      · exact P.mul_mem_left _ (hb_min (a + b - c) (by omega))
    have hmem_a : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_a, Nat.add_sub_cancel_left] at hsum
    have hprod : TauCeti.dehomogenize i (homogeneousComponent a F) *
        TauCeti.dehomogenize i (homogeneousComponent b G) ∈ P := by
      rw [← map_mul]
      simpa using P.sub_mem hsum hrest
    exact (hP.mem_or_mem hprod).elim ha hb

private theorem homogenization_injective {M : ℕ} (i : Fin (M + 1)) :
    Function.Injective (fun I : Ideal (MvPolynomial (Fin M) k) ↦ (I.homogenization i).toIdeal) := by
  intro I J h
  have := congrArg (Ideal.map (TauCeti.dehomogenize i)) h
  simpa only [Ideal.map_dehomogenize_homogenization] using this

private theorem homogenization_mono {M : ℕ} (i : Fin (M + 1))
    {I J : Ideal (MvPolynomial (Fin M) k)} (h : I ≤ J) :
    (I.homogenization i).toIdeal ≤ (J.homogenization i).toIdeal :=
  fun _ hF ↦ Ideal.mem_homogenization_iff.mpr fun d ↦
    h (Ideal.mem_homogenization_iff.mp hF d)

private theorem ringKrullDim_quotient_homogenization_ge {M : ℕ} (i : Fin (M + 1))
    (P : Ideal (MvPolynomial (Fin M) k)) [hP : P.IsPrime] :
    ringKrullDim (MvPolynomial (Fin M) k ⧸ P) + 1 ≤
      ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ (P.homogenization i).toIdeal) := by
  let H : Ideal (MvPolynomial (Fin (M + 1)) k) := (P.homogenization i).toIdeal
  have _ : H.IsPrime := isPrime_homogenization i P
  let φ : MvPolynomial (Fin (M + 1)) k →+* MvPolynomial (Fin M) k ⧸ P :=
    (Ideal.Quotient.mk P).comp (TauCeti.dehomogenize (R := k) i).toRingHom
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨rename i.succAbove p, ?_⟩
    simp [φ]
  have hle : H ≤ RingHom.ker φ := fun f hf ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.dehomogenize_mem_of_mem_homogenization hf
  have hne : H ≠ RingHom.ker φ := by
    intro heq
    have hmem_ker : X i - 1 ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one, sub_self, map_zero]
    rw [← heq] at hmem_ker
    have h0 := (Ideal.mem_homogenization_iff.mp hmem_ker) 0
    have hc0 : homogeneousComponent 0 (X i - 1 : MvPolynomial (Fin (M + 1)) k) = -1 := by
      rw [homogeneousComponent_zero]
      change C (constantCoeff (X i - 1 : MvPolynomial (Fin (M + 1)) k)) = -1
      rw [map_sub, constantCoeff_X, map_one, zero_sub, map_neg, map_one]
    rw [hc0, map_neg, map_one, Ideal.neg_mem_iff] at h0
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h0)
  have hlt : H < RingHom.ker φ := lt_of_le_of_ne hle hne
  have hdim := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ_surj)] at hdim
  exact hdim

private def partialSum (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, f n

private def shiftSum (δ : ℕ) (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ r ∈ Finset.range δ, f (N + r)

private theorem partialSum_mono {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (N : ℕ) :
    partialSum f N ≤ partialSum g N :=
  Finset.sum_le_sum fun n _ ↦ h n

private theorem partialSum_shiftSum_le (δ : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    partialSum (shiftSum δ f) N ≤ shiftSum δ (partialSum f) N := by
  simp only [partialSum, shiftSum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hsub : (Finset.range N).image (· + r) ⊆ Finset.range (N + r) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hn; omega)
  calc ∑ n ∈ Finset.range N, f (n + r)
      = ∑ m ∈ (Finset.range N).image (· + r), f m :=
        (Finset.sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h).symm
    _ ≤ ∑ m ∈ Finset.range (N + r), f m :=
        Finset.sum_le_sum_of_subset hsub

private theorem partialSum_le_shiftSum {f g : ℕ → ℕ} {δ : ℕ}
    (hlt : ∀ n < δ, g n ≤ f n) (hadd : ∀ n, g (n + δ) + f n ≤ f (n + δ)) (N : ℕ) :
    partialSum g N ≤ shiftSum δ f N := by
  have h1 : partialSum g N ≤ partialSum g (N + δ) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_add_right N δ))
  have h2 : partialSum g (N + δ) + partialSum f N ≤ partialSum f (N + δ) := by
    simp only [partialSum]
    rw [Nat.add_comm N δ, Finset.sum_range_add g δ N, Finset.sum_range_add f δ N,
      add_assoc, ← Finset.sum_add_distrib]
    have hsum_add :
        ∑ x ∈ Finset.range N, (g (δ + x) + f x) ≤ ∑ x ∈ Finset.range N, f (δ + x) :=
      Finset.sum_le_sum fun n _ ↦ by simpa only [Nat.add_comm δ n] using hadd n
    exact add_le_add (Finset.sum_le_sum fun n hn ↦ hlt n (Finset.mem_range.mp hn)) hsum_add
  have h3 : partialSum f (N + δ) = partialSum f N + shiftSum δ f N :=
    Finset.sum_range_add f N δ
  rw [h3] at h2
  omega

private theorem iterPartialSum_shiftSum_le (k δ : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    partialSum^[k] (shiftSum δ f) N ≤ shiftSum δ (partialSum^[k] f) N := by
  induction k generalizing N with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (partialSum_mono ih N).trans (partialSum_shiftSum_le δ (partialSum^[k] f) N)

private theorem iterPartialSum_mono (k : ℕ) {f g : ℕ → ℕ}
    (h : ∀ n, f n ≤ g n) (N : ℕ) :
    partialSum^[k] f N ≤ partialSum^[k] g N := by
  induction k generalizing N with
  | zero => exact h N
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialSum_mono ih N

private theorem iterPartialSum_choose_le (k m A : ℕ) {f : ℕ → ℕ}
    (hf : ∀ n, (n + m).choose m ≤ f (n + A)) (N : ℕ) :
    (N + (m + k)).choose (m + k) ≤ partialSum^[k] f (N + A + k) := by
  induction k generalizing N with
  | zero => simpa using hf N
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hsub : (Finset.range (N + 1)).image (· + (A + k)) ⊆ Finset.range (N + A + (k + 1)) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hn; omega)
    calc (N + (m + (k + 1))).choose (m + (k + 1))
        = (N + (m + k) + 1).choose ((m + k) + 1) := by
          rw [show N + (m + (k + 1)) = N + (m + k) + 1 by omega,
            show m + (k + 1) = (m + k) + 1 by omega]
      _ = ∑ n ∈ Finset.range (N + 1), (n + (m + k)).choose (m + k) :=
          (Nat.sum_range_add_choose N (m + k)).symm
      _ ≤ ∑ n ∈ Finset.range (N + 1), partialSum^[k] f (n + A + k) :=
          Finset.sum_le_sum fun n _ ↦ ih n
      _ = ∑ x ∈ (Finset.range (N + 1)).image (· + (A + k)), partialSum^[k] f x := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]
          exact Finset.sum_congr rfl fun n _ ↦ congrArg (partialSum^[k] f) (add_assoc n A k)
      _ ≤ partialSum (partialSum^[k] f) (N + A + (k + 1)) :=
          Finset.sum_le_sum_of_subset hsub

private theorem pow_add_mul_le (M E N : ℕ) (hEN : E ≤ N) :
    (N + E) ^ M * N ≤ N ^ M * (N + 3 ^ M * E) := by
  induction M with
  | zero => simp
  | succ M ih =>
    calc (N + E) ^ (M + 1) * N
        = (N + E) * ((N + E) ^ M * N) := by ring
      _ ≤ (N + E) * (N ^ M * (N + 3 ^ M * E)) := Nat.mul_le_mul_left _ ih
      _ = N ^ M * (N * N + (3 ^ M + 1) * E * N + 3 ^ M * E * E) := by ring
      _ ≤ N ^ M * (N * N + (3 ^ M + 1) * E * N + 3 ^ M * E * N) := by
          refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
          exact Nat.mul_le_mul_left _ hEN
      _ = N ^ M * (N * N + (2 * 3 ^ M + 1) * E * N) := by ring
      _ ≤ N ^ M * (N * N + 3 ^ (M + 1) * E * N) := by
          refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
          have h3 : 2 * 3 ^ M + 1 ≤ 3 ^ (M + 1) := by
            have h1 : 1 ≤ 3 ^ M := Nat.one_le_pow M 3 (by decide)
            rw [pow_succ]
            omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = N ^ (M + 1) * (N + 3 ^ (M + 1) * E) := by ring

private theorem le_of_forall_mul_choose_le {M C B D : ℕ}
    (h : ∀ N : ℕ, C * (N + M).choose M ≤ B * (N + D + M).choose M) :
    C ≤ B := by
  by_contra hlt
  have hBC : B + 1 ≤ C := by omega
  have hpow : ∀ N : ℕ, (B + 1) * N ^ M ≤ B * (N + D + M) ^ M := fun N ↦ by
    have hmul : (B + 1) * (M.factorial * (N + M).choose M) ≤
        B * (M.factorial * (N + D + M).choose M) := by
      calc (B + 1) * (M.factorial * (N + M).choose M)
          = M.factorial * ((B + 1) * (N + M).choose M) := by ring
        _ ≤ M.factorial * (C * (N + M).choose M) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBC)
        _ ≤ M.factorial * (B * (N + D + M).choose M) := Nat.mul_le_mul_left _ (h N)
        _ = B * (M.factorial * (N + D + M).choose M) := by ring
    have hdesc : ∀ K : ℕ, M.factorial * (K + M).choose M = (K + M).descFactorial M := fun K ↦
      (Nat.descFactorial_eq_factorial_mul_choose (K + M) M).symm
    have hlo : N ^ M ≤ (N + M).descFactorial M := by
      rw [Nat.descFactorial_eq_prod_range]
      calc N ^ M = ∏ _i ∈ Finset.range M, N := by simp
        _ ≤ ∏ i ∈ Finset.range M, (N + M - i) :=
            Finset.prod_le_prod fun i hi ↦ by
              rw [Finset.mem_range] at hi; omega
    have hhi : (N + D + M).descFactorial M ≤ (N + D + M) ^ M := by
      rw [Nat.descFactorial_eq_prod_range]
      calc ∏ i ∈ Finset.range M, (N + D + M - i)
          ≤ ∏ _i ∈ Finset.range M, (N + D + M) :=
            Finset.prod_le_prod fun i _ ↦ Nat.sub_le _ _
        _ = (N + D + M) ^ M := by simp
    rw [hdesc, hdesc] at hmul
    exact (Nat.mul_le_mul_left _ hlo).trans (hmul.trans (Nat.mul_le_mul_left _ hhi))
  let E := D + M
  let N := B * 3 ^ M * E + E + 1
  have hN_pos : 0 < N := by omega
  have hEN : E ≤ N := by omega
  have hstep1 := hpow N
  have hstep2 : B * (N + E) ^ M * N ≤ B * (N ^ M * (N + 3 ^ M * E)) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left B (pow_add_mul_le M E N hEN)
  have hstep3 : B * (N ^ M * (N + 3 ^ M * E)) < (B + 1) * N ^ M * N := by
    have hlt_N : B * 3 ^ M * E < N := by omega
    have hNM_pos : 0 < N ^ M := pow_pos hN_pos M
    calc B * (N ^ M * (N + 3 ^ M * E))
        = N ^ M * (B * N + B * 3 ^ M * E) := by ring
      _ < N ^ M * (B * N + N) :=
          Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hlt_N _) hNM_pos
      _ = (B + 1) * N ^ M * N := by ring
  have hstep4 : (B + 1) * N ^ M * N ≤ B * (N + E) ^ M * N := by
    have heq : N + D + M = N + E := by omega
    rw [heq] at hstep1
    exact Nat.mul_le_mul_right N hstep1
  omega

private noncomputable def localizationQuotPresentation {M t : ℕ}
    (u : MvPolynomial (Fin M) k) (g : Fin t → MvPolynomial (Fin M) k) :
    Algebra.Presentation k
      (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin t ↦
        algebraMap (MvPolynomial (Fin M) k) (Localization.Away u) (g i)))
      (Fin (M + 1)) (Fin (t + 1)) := by
  let R := MvPolynomial (Fin M) k
  let L := Localization.Away u
  let I := Ideal.span (Set.range fun i : Fin t ↦ algebraMap R L (g i))
  let A := L ⧸ I
  let invU : L := IsLocalization.Away.invSelf u
  let gen : Fin (M + 1) → A :=
    Fin.snoc (fun i : Fin M ↦ Ideal.Quotient.mk I (algebraMap R L (X i)))
      (Ideal.Quotient.mk I invU)
  let φ : MvPolynomial (Fin (M + 1)) k →ₐ[k] A := aeval gen
  have hφ_cast : ∀ p : R,
      φ (rename Fin.castSucc p) = Ideal.Quotient.mk I (algebraMap R L p) := by
    intro p
    have heq : φ.comp (rename Fin.castSucc) = (Ideal.Quotient.mkₐ k I).comp
        (IsScalarTower.toAlgHom k R L) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ, gen]
      rfl
    exact AlgHom.congr_fun heq p
  have hinv : invU * algebraMap R L u = 1 := by
    dsimp only [invU, IsLocalization.Away.invSelf]
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
    exact IsLocalization.mk'_self' L
  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨p, m⟩, hx⟩ := IsLocalization.mk'_surjective (.powers u) x
    obtain ⟨n, hn⟩ := m.2
    change u ^ n = m.1 at hn
    refine ⟨rename Fin.castSucc p * X (Fin.last M) ^ n, ?_⟩
    rw [map_mul, map_pow, hφ_cast]
    have hXlast : φ (X (Fin.last M)) = Ideal.Quotient.mk I invU := by simp [φ, gen]
    rw [hXlast, ← map_pow, ← map_mul]
    congr 1
    rw [← hx]
    apply (IsLocalization.Away.algebraMap_isUnit (S := L) u |>.pow n).mul_right_cancel
    rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one, ← map_pow,
      mul_comm (IsLocalization.mk' L p m), hn]
    exact (IsLocalization.mk'_spec' L p m).symm
  let rel : Fin (t + 1) → MvPolynomial (Fin (M + 1)) k :=
    Fin.cons (X (Fin.last M) * rename Fin.castSucc u - 1) fun i ↦ rename Fin.castSucc (g i)
  have hker : Ideal.span (Set.range rel) = RingHom.ker φ.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [rel, Fin.cons_zero, map_sub, map_mul, map_one, hφ_cast]
        have hXlast : φ (X (Fin.last M)) = Ideal.Quotient.mk I invU := by simp [φ, gen]
        rw [hXlast, ← map_mul, hinv, map_one, sub_self]
      · simp only [rel, Fin.cons_succ, hφ_cast]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range.mpr ⟨i, rfl⟩))
    · let K := Ideal.span (Set.range rel)
      have hxu : Ideal.Quotient.mk K (X (Fin.last M)) *
          Ideal.Quotient.mk K (rename Fin.castSucc u) = 1 := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk K), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨0, rfl⟩
      have hu_unit : IsUnit ((Ideal.Quotient.mkₐ k K).comp (rename Fin.castSucc) u) :=
        IsUnit.of_mul_eq_one (Ideal.Quotient.mk K (X (Fin.last M))) (by rw [mul_comm]; exact hxu)
      let ψL : L →ₐ[k] MvPolynomial (Fin (M + 1)) k ⧸ K :=
        IsLocalization.Away.liftAlgHom u hu_unit
      have hψL_I : ∀ x ∈ I, ψL x = 0 := by
        intro x hx
        refine Submodule.span_induction (p := fun y _ ↦ ψL y = 0) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          change IsLocalization.Away.lift u hu_unit (algebraMap R L (g i)) = 0
          rw [IsLocalization.Away.lift_eq]
          change Ideal.Quotient.mk K (rename Fin.castSucc (g i)) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i.succ, rfl⟩)
        · simp
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro r a _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero]
      let ψA : A →ₐ[k] MvPolynomial (Fin (M + 1)) k ⧸ K :=
        Ideal.Quotient.liftₐ I ψL hψL_I
      have hcomp : ψA.comp φ = Ideal.Quotient.mkₐ k K := by
        apply MvPolynomial.algHom_ext
        intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [AlgHom.comp_apply, φ, aeval_X, gen, Fin.snoc_last,
            Ideal.Quotient.mkₐ_eq_mk]
          apply hu_unit.mul_right_cancel
          change ψL invU * Ideal.Quotient.mk K (rename Fin.castSucc u) =
            Ideal.Quotient.mk K (X (Fin.last M)) * Ideal.Quotient.mk K (rename Fin.castSucc u)
          rw [hxu]
          have h2 : Ideal.Quotient.mk K (rename Fin.castSucc u) = ψL (algebraMap R L u) := by
            change _ = IsLocalization.Away.lift u hu_unit (algebraMap R L u)
            rw [IsLocalization.Away.lift_eq]; rfl
          rw [h2, ← map_mul, hinv, map_one]
        · simp only [AlgHom.comp_apply, φ, aeval_X, gen, Fin.snoc_castSucc,
            Ideal.Quotient.mkₐ_eq_mk]
          change IsLocalization.Away.lift u hu_unit (algebraMap R L (X i)) = _
          rw [IsLocalization.Away.lift_eq]
          simp
      intro p hp
      have h0 : Ideal.Quotient.mk K p = 0 := by
        have h1 := AlgHom.congr_fun hcomp p
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
        rw [← h1]
        change ψA (φ p) = 0
        rw [show φ p = 0 from hp, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact
    { Algebra.Generators.ofSurjective gen hsurj with
      relation := rel
      span_range_relation_eq_ker := by
        change Ideal.span (Set.range rel) = RingHom.ker (aeval gen).toRingHom
        exact hker }

/-- **Exact Affine Bézout Bound**: if `g₀, …, g_{t-1} ∈ k[Y₀, …, Y_{M-1}]` have degrees
`≤ δ j` and cut out a ring of Krull dimension `≤ M - j` in `Localization.Away u` at every step
`j = 0, …, t`, then the number of minimal primes at step `t` is at most `∏ j, δ j`. -/
theorem card_minimalPrimes_le_bezout {M t : ℕ} (ht : t ≤ M)
    (u : MvPolynomial (Fin M) k) (g : Fin t → MvPolynomial (Fin M) k)
    (δ : Fin t → ℕ) (hδ_deg : ∀ j, (g j).totalDegree ≤ δ j)
    (hdim : ∀ j : Fin (t + 1),
      ringKrullDim (Localization.Away u ⧸
        Ideal.span (Set.range fun i : Fin j.1 ↦
          algebraMap (MvPolynomial (Fin M) k) (Localization.Away u)
            (g ⟨i.1, by omega⟩))) ≤ ((M - j.1 : ℕ) : WithBot ℕ∞)) :
    Nat.card (minimalPrimes (Localization.Away u ⧸
      Ideal.span (Set.range fun j : Fin t ↦
        algebraMap (MvPolynomial (Fin M) k) (Localization.Away u) (g j)))) ≤
      ∏ j : Fin t, δ j := by
  classical
  let R := MvPolynomial (Fin M) k
  let L := Localization.Away u
  let Ij : ∀ j : Fin (t + 1), Ideal L := fun j ↦
    Ideal.span (Set.range fun i : Fin j.1 ↦ algebraMap R L (g ⟨i.1, by omega⟩))
  let Aj : ∀ j : Fin (t + 1), Type u := fun j ↦ L ⧸ Ij j
  have hAt_eq : (L ⧸ Ideal.span (Set.range fun i : Fin t ↦ algebraMap R L (g i))) ≃+*
      Aj (Fin.last t) :=
    (Ideal.quotientEquivAlgOfEq k (by dsimp only [Ij]; rfl)).toRingEquiv
  have hmap_symm_self : ∀ Q : Ideal (L ⧸ Ideal.span (Set.range fun i : Fin t ↦
      algebraMap R L (g i))), (Q.map hAt_eq.toRingHom).map hAt_eq.symm.toRingHom = Q := fun Q ↦ by
    rw [Ideal.map_map]
    convert Ideal.map_id Q
    ext x
    exact hAt_eq.symm_apply_apply x
  have hmap_self_symm : ∀ Q : Ideal (Aj (Fin.last t)),
      (Q.map hAt_eq.symm.toRingHom).map hAt_eq.toRingHom = Q := fun Q ↦ by
    rw [Ideal.map_map]
    convert Ideal.map_id Q
    ext x
    exact hAt_eq.apply_symm_apply x
  have hcard_eq : Nat.card (minimalPrimes (L ⧸ Ideal.span (Set.range fun i : Fin t ↦
      algebraMap R L (g i)))) = Nat.card (minimalPrimes (Aj (Fin.last t))) := by
    refine Nat.card_congr
      { toFun := fun ⟨Q, hQ⟩ ↦ ⟨Q.map hAt_eq.toRingHom, by
          have _ : Q.IsPrime := hQ.1.1
          have hP : (Q.map hAt_eq.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv hAt_eq
          refine ⟨⟨hP, bot_le⟩, fun Q' hQ' hle ↦ ?_⟩
          have _ : Q'.IsPrime := hQ'.1
          have hle' : Q'.map hAt_eq.symm.toRingHom ≤ Q := by
            have h1 := Ideal.map_mono (f := hAt_eq.symm.toRingHom) hle
            rwa [hmap_symm_self] at h1
          have hQ'_prime : (Q'.map hAt_eq.symm.toRingHom).IsPrime :=
            Ideal.map_isPrime_of_equiv hAt_eq.symm
          have heq' : Q = Q'.map hAt_eq.symm.toRingHom :=
            le_antisymm (hQ.2 ⟨hQ'_prime, bot_le⟩ hle') hle'
          rw [heq', hmap_self_symm]⟩
        invFun := fun ⟨Q, hQ⟩ ↦ ⟨Q.map hAt_eq.symm.toRingHom, by
          have _ : Q.IsPrime := hQ.1.1
          have hP : (Q.map hAt_eq.symm.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv hAt_eq.symm
          refine ⟨⟨hP, bot_le⟩, fun Q' hQ' hle ↦ ?_⟩
          have _ : Q'.IsPrime := hQ'.1
          have hle' : Q'.map hAt_eq.toRingHom ≤ Q := by
            have h1 := Ideal.map_mono (f := hAt_eq.toRingHom) hle
            rwa [hmap_self_symm] at h1
          have hQ'_prime : (Q'.map hAt_eq.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv hAt_eq
          have heq' : Q = Q'.map hAt_eq.toRingHom :=
            le_antisymm (hQ.2 ⟨hQ'_prime, bot_le⟩ hle') hle'
          rw [heq', hmap_symm_self]⟩
        left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (hmap_symm_self Q)
        right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (hmap_self_symm Q) }
  rw [hcard_eq]
  rcases subsingleton_or_nontrivial (Aj (Fin.last t)) with hsub | hnt
  · have hE : IsEmpty (minimalPrimes (Aj (Fin.last t))) := ⟨fun ⟨Q, hQ⟩ ↦
      hQ.1.1.ne_top (Subsingleton.elim Q ⊤)⟩
    simp
  have hnoeth : ∀ j : Fin (t + 1), IsNoetherianRing (Aj j) := fun j ↦ by
    have _ : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
    exact Ideal.Quotient.isNoetherianRing (Ij j)
  let pull : ∀ j : Fin (t + 1), Ideal (Aj j) →
      HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) := fun j Q ↦
    Ideal.homogenization (Q.comap ((Ideal.Quotient.mk (Ij j)).comp (algebraMap R L))) 0
  have hpull_inj : ∀ j : Fin (t + 1), Set.InjOn (pull j) (minimalPrimes (Aj j)) := by
    intro j Q₁ hQ₁ Q₂ hQ₂ heq
    have h1 := homogenization_injective (k := k) 0 (congrArg HomogeneousIdeal.toIdeal heq)
    have h2 : (Q₁.comap (Ideal.Quotient.mk (Ij j))).comap (algebraMap R L) =
        (Q₂.comap (Ideal.Quotient.mk (Ij j))).comap (algebraMap R L) := h1
    have h3 : Q₁.comap (Ideal.Quotient.mk (Ij j)) = Q₂.comap (Ideal.Quotient.mk (Ij j)) := by
      have hp1 : (Q₁.comap (Ideal.Quotient.mk (Ij j))).IsPrime :=
        Ideal.IsPrime.comap (Ideal.Quotient.mk (Ij j)) (hK := hQ₁.1.1)
      have hp2 : (Q₂.comap (Ideal.Quotient.mk (Ij j))).IsPrime :=
        Ideal.IsPrime.comap (Ideal.Quotient.mk (Ij j)) (hK := hQ₂.1.1)
      have hspec := PrimeSpectrum.localization_comap_injective L (.powers u)
        (a₁ := ⟨Q₁.comap (Ideal.Quotient.mk (Ij j)), hp1⟩)
        (a₂ := ⟨Q₂.comap (Ideal.Quotient.mk (Ij j)), hp2⟩) (PrimeSpectrum.ext h2)
      exact congrArg PrimeSpectrum.asIdeal hspec
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h3
  let Sj : ∀ j : Fin (t + 1),
      Finset (HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) := fun j ↦
    have _ := hnoeth j
    ((minimalPrimes.finite_of_isNoetherianRing (Aj j)).image (pull j)).toFinset
  let Jj : ∀ j : Fin (t + 1), Ideal (MvPolynomial (Fin (M + 1)) k) := fun j ↦
    ⨅ P ∈ Sj j, P.toIdeal
  have hJj_hom : ∀ j : Fin (t + 1),
      (Jj j).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) k) := fun j ↦ by
    intro d F hF
    rw [Ideal.mem_iInf]
    intro P
    rw [Ideal.mem_iInf]
    intro hP
    exact P.isHomogeneous d (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hF P) hP)
  have hdim_min : ∀ (j : Fin (t + 1)) (Q : Ideal (Aj j)), Q ∈ minimalPrimes (Aj j) →
      ringKrullDim (Aj j ⧸ Q) = ((M - j.1 : ℕ) : WithBot ℕ∞) := by
    intro j Q hQ
    let Pj := localizationQuotPresentation (k := k) u (fun i : Fin j.1 ↦ g ⟨i.1, by omega⟩)
    have hPj_dim : Pj.dimension = M - j.1 := by
      simp only [Algebra.Presentation.dimension, Nat.card_fin]
      omega
    have h1 := Pj.ringKrullDim_quotient_of_mem_minimalPrimes (hPj_dim.symm ▸ hdim j) hQ
    rwa [hPj_dim] at h1
  have hhomG : ∀ j : Fin t, ∃ G : MvPolynomial (Fin (M + 1)) k,
      G.IsHomogeneous (δ j) ∧ TauCeti.dehomogenize 0 G = g j := fun j ↦
    TauCeti.exists_isHomogeneous_dehomogenize_eq 0 (hδ_deg j)
  choose Gj hGj_hom hGj_dehom using hhomG
  have hGj_notMem : ∀ (j : Fin t) (P : HomogeneousIdeal _), P ∈ Sj j.castSucc →
      Gj j ∉ P.toIdeal := by
    intro j P hP hmem
    have hP' := (Set.Finite.mem_toFinset _).mp hP
    obtain ⟨Q, hQ, rfl⟩ := hP'
    rw [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff_of_isHomogeneous (hGj_hom j),
      hGj_dehom j, Ideal.mem_comap] at hmem
    let π : Aj j.castSucc →+* Aj j.succ :=
      Ideal.Quotient.factor (Ideal.span_mono (by
        rintro _ ⟨i, rfl⟩
        have hi : i.1 < j.1 := by simpa only [Fin.val_castSucc] using i.2
        exact ⟨⟨i.1, by simp only [Fin.val_succ]; omega⟩, rfl⟩))
    have hkerπ : RingHom.ker π ≤ Q := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ij j.succ) y = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      have hsub : Ij j.succ ≤ Q.comap (Ideal.Quotient.mk (Ij j.castSucc)) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i.1 < j.1
        · change Ideal.Quotient.mk (Ij j.castSucc) (algebraMap R L (g ⟨i.1, _⟩)) ∈ Q
          have hmem_span : algebraMap R L (g ⟨i.1, by omega⟩) ∈ Ij j.castSucc :=
            Ideal.subset_span ⟨⟨i.1, by simpa using hi⟩, rfl⟩
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem_span]
          exact Q.zero_mem
        · have hi2 : i.1 < j.1 + 1 := by simpa only [Fin.val_succ] using i.2
          have hij : i.1 = j.1 := by omega
          have heq : (⟨i.1, by omega⟩ : Fin t) = j := Fin.ext hij
          change Ideal.Quotient.mk (Ij j.castSucc) (algebraMap R L (g ⟨i.1, _⟩)) ∈ Q
          rw [heq]
          exact hmem
      exact hsub hx
    let factorQ : Aj j.succ →+* Aj j.castSucc ⧸ Q :=
      Ideal.Quotient.lift (Ij j.succ)
        ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk (Ij j.castSucc)))
        (fun y hy ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hkerπ (Ideal.Quotient.eq_zero_iff_mem.mpr hy))
    have hfactor_surj : Function.Surjective factorQ := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk (Ij j.succ) y, rfl⟩
    have hdim_le : ringKrullDim (Aj j.castSucc ⧸ Q) ≤ ringKrullDim (Aj j.succ) :=
      ringKrullDim_le_of_surjective factorQ hfactor_surj
    rw [hdim_min j.castSucc Q hQ] at hdim_le
    have hcontra := hdim_le.trans (hdim j.succ)
    have hnat : M - j.1 ≤ M - (j.1 + 1) := by exact_mod_cast hcontra
    omega
  have hJj_step : ∀ j : Fin t, Jj j.castSucc ⊔ Ideal.span {Gj j} ≤ Jj j.succ := by
    intro j
    refine sup_le ?_ ?_
    · refine le_iInf₂ fun P' hP' ↦ ?_
      obtain ⟨Q', hQ', rfl⟩ := (Set.Finite.mem_toFinset _).mp hP'
      let π : Aj j.castSucc →+* Aj j.succ :=
        Ideal.Quotient.factor (Ideal.span_mono (by
          rintro _ ⟨i, rfl⟩
          have hi : i.1 < j.1 := by simpa only [Fin.val_castSucc] using i.2
          exact ⟨⟨i.1, by simp only [Fin.val_succ]; omega⟩, rfl⟩))
      have hQ1_prime : (Q'.comap π).IsPrime := Ideal.IsPrime.comap π (hK := hQ'.1.1)
      obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (Aj j.castSucc)))
        (J := Q'.comap π) (by exact bot_le)
      have hPmem : pull j.castSucc Q ∈ Sj j.castSucc :=
        (Set.Finite.mem_toFinset _).mpr ⟨Q, hQ, rfl⟩
      refine (biInf_le (fun P : HomogeneousIdeal _ ↦ P.toIdeal) hPmem).trans ?_
      refine homogenization_mono 0 fun f hf ↦ ?_
      exact hQle hf
    · rw [Ideal.span_singleton_le_iff_mem]
      refine Ideal.mem_iInf.mpr fun P' ↦ Ideal.mem_iInf.mpr fun hP' ↦ ?_
      obtain ⟨Q', hQ', rfl⟩ := (Set.Finite.mem_toFinset _).mp hP'
      rw [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff_of_isHomogeneous (hGj_hom j),
        hGj_dehom j, Ideal.mem_comap]
      change Ideal.Quotient.mk (Ij j.succ) (algebraMap R L (g j)) ∈ Q'
      have hmemI : algebraMap R L (g j) ∈ Ij j.succ :=
        Ideal.subset_span ⟨⟨j.1, by simp [Fin.val_succ]⟩, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemI]
      exact Q'.zero_mem
  let hj : ∀ j : Fin (t + 1), ℕ → ℕ := fun j n ↦
    Module.finrank k (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) (Jj j) n)
  have _ : ∀ n, Module.Finite k (homogeneousSubmodule (Fin (M + 1)) k n) :=
    fun n ↦ TauCeti.homogeneousSubmodule_moduleFinite n
  have hstep_ineq : ∀ (j : Fin t) (N : ℕ),
      partialSum (hj j.succ) N ≤ shiftSum (δ j) (hj j.castSucc) N := by
    intro j N
    let ℬ := quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) (Jj j.castSucc)
    let _ : GradedAlgebra ℬ := gradedAlgebraQuotientPiece _ (Jj j.castSucc) (hJj_hom j.castSucc)
    let gbar : MvPolynomial (Fin (M + 1)) k ⧸ Jj j.castSucc :=
      Ideal.Quotient.mk (Jj j.castSucc) (Gj j)
    have hgbar_mem : gbar ∈ ℬ (δ j) := mk_mem_quotientPiece _ _ (hGj_hom j)
    have hgbar_reg : IsLeftRegular gbar := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : Gj j * (a - b) ∈ Jj j.castSucc := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub]
        exact sub_eq_zero.mpr hxy
      rw [Ideal.Quotient.eq]
      refine Ideal.mem_iInf.mpr fun P ↦ Ideal.mem_iInf.mpr fun hP ↦ ?_
      have hP_prime : P.toIdeal.IsPrime := by
        obtain ⟨Q, hQ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hP
        have _ : (Q.comap ((Ideal.Quotient.mk (Ij j.castSucc)).comp (algebraMap R L))).IsPrime :=
          Ideal.IsPrime.comap _ (hK := hQ.1.1)
        exact isPrime_homogenization 0 _
      have hPmem : Gj j * (a - b) ∈ P.toIdeal :=
        Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hsub P) hP
      exact (hP_prime.mem_or_mem hPmem).resolve_left (hGj_notMem j P hP)
    have hle_sup : ∀ n, hj j.succ n ≤
        Module.finrank k (quotientPiece ℬ (Ideal.span {gbar}) n) := fun n ↦ by
      have hmap_span : (Ideal.span {Gj j}).map (Ideal.Quotient.mkₐ k (Jj j.castSucc)) =
          Ideal.span {gbar} := by
        rw [Ideal.map_span, Set.image_singleton]; rfl
      have hfin_eq : Module.finrank k (quotientPiece ℬ (Ideal.span {gbar}) n) =
          Module.finrank k (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k)
            (Jj j.castSucc ⊔ Ideal.span {Gj j}) n) := by
        rw [← hmap_span, ← map_quotientPiece_quotientPiece]
        exact ((DoubleQuot.quotQuotEquivQuotSupₐ k (Jj j.castSucc)
          (Ideal.span {Gj j})).toLinearEquiv.finrank_map_eq _).symm
      rw [hfin_eq]
      let fac : (MvPolynomial (Fin (M + 1)) k ⧸ (Jj j.castSucc ⊔ Ideal.span {Gj j})) →ₗ[k]
          (MvPolynomial (Fin (M + 1)) k ⧸ Jj j.succ) :=
        (Ideal.Quotient.factorₐ k (hJj_step j)).toLinearMap
      have hmap_fac : (quotientPiece (homogeneousSubmodule (Fin (M + 1)) k)
          (Jj j.castSucc ⊔ Ideal.span {Gj j}) n).map fac =
          quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) (Jj j.succ) n := by
        ext x
        simp only [Submodule.mem_map, mem_quotientPiece_iff]
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
          exact ⟨f, hf, rfl⟩
        · rintro ⟨f, hf, rfl⟩
          exact ⟨Ideal.Quotient.mk _ f, ⟨f, hf, rfl⟩, rfl⟩
      dsimp only [hj]
      rw [← hmap_fac]
      exact Submodule.finrank_map_le fac _
    refine partialSum_le_shiftSum (fun n hn ↦ ?_) (fun n ↦ ?_) N
    · exact (hle_sup n).trans_eq (finrank_quotientPiece_span_singleton_of_lt ℬ hgbar_mem hn)
    · have hadd := finrank_quotientPiece_span_singleton_add ℬ hgbar_mem hgbar_reg n
      rw [Nat.add_comm (δ j) n] at hadd
      exact (add_le_add (hle_sup (n + δ j)) le_rfl).trans_eq hadd
  have h0_le : ∀ n, hj 0 n ≤ (n + M).choose M := fun n ↦ by
    have hmap0 : (homogeneousSubmodule (Fin (M + 1)) k n).map
        (Ideal.Quotient.mkₐ k (Jj 0)).toLinearMap =
        quotientPiece (homogeneousSubmodule (Fin (M + 1)) k) (Jj 0) n := by
      ext x
      simp only [Submodule.mem_map, mem_quotientPiece_iff]
      rfl
    dsimp only [hj]
    rw [← hmap0, ← finrank_homogeneousSubmodule (k := k) M n]
    exact Submodule.finrank_map_le (Ideal.Quotient.mkₐ k (Jj 0)).toLinearMap _
  have hiter : ∀ (j : ℕ) (hj_le : j ≤ t) (N : ℕ),
      partialSum^[j] (hj ⟨j, Nat.lt_succ_of_le hj_le⟩) N ≤
        (∏ i : Fin j, δ ⟨i.1, by omega⟩) *
          (N + (∑ i : Fin j, δ ⟨i.1, by omega⟩) + M).choose M := by
    intro j
    induction j with
    | zero =>
      intro _ N
      simpa using h0_le N
    | succ j ih =>
      intro hj_le N
      let jf : Fin t := ⟨j, by omega⟩
      have h1 : partialSum (hj jf.succ) ≤ shiftSum (δ jf) (hj jf.castSucc) :=
        fun n ↦ hstep_ineq jf n
      have h2 : partialSum^[j + 1] (hj jf.succ) N ≤
          shiftSum (δ jf) (partialSum^[j] (hj jf.castSucc)) N := by
        rw [Function.iterate_succ_apply]
        exact (iterPartialSum_mono j h1 N).trans
          (iterPartialSum_shiftSum_le j (δ jf) (hj jf.castSucc) N)
      refine h2.trans ?_
      dsimp only [shiftSum]
      calc ∑ r ∈ Finset.range (δ jf), partialSum^[j] (hj jf.castSucc) (N + r)
          ≤ ∑ r ∈ Finset.range (δ jf),
              (∏ i : Fin j, δ ⟨i.1, by omega⟩) *
                (N + r + (∑ i : Fin j, δ ⟨i.1, by omega⟩) + M).choose M :=
            Finset.sum_le_sum fun r _ ↦ ih (by omega) (N + r)
        _ ≤ ∑ _r ∈ Finset.range (δ jf),
              (∏ i : Fin j, δ ⟨i.1, by omega⟩) *
                (N + (∑ i : Fin (j + 1), δ ⟨i.1, by omega⟩) + M).choose M := by
            refine Finset.sum_le_sum fun r hr ↦ Nat.mul_le_mul_left _ (Nat.choose_le_choose M ?_)
            have hr' : r < δ jf := Finset.mem_range.mp hr
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, jf] at hr' ⊢
            omega
        _ = (∏ i : Fin (j + 1), δ ⟨i.1, by omega⟩) *
              (N + (∑ i : Fin (j + 1), δ ⟨i.1, by omega⟩) + M).choose M := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, jf]
            ring
  have hS_prime : ∀ P ∈ Sj (Fin.last t), P.toIdeal.IsPrime := fun P hP ↦ by
    obtain ⟨Q, hQ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hP
    have _ : (Q.comap ((Ideal.Quotient.mk (Ij (Fin.last t))).comp (algebraMap R L))).IsPrime :=
      Ideal.IsPrime.comap _ (hK := hQ.1.1)
    exact isPrime_homogenization 0 _
  have hS_incomp : ∀ P ∈ Sj (Fin.last t), ∀ Q ∈ Sj (Fin.last t),
      P.toIdeal ≤ Q.toIdeal → P = Q := by
    intro P₁ hP₁ P₂ hP₂ hle
    obtain ⟨Q₁, hQ₁, rfl⟩ := (Set.Finite.mem_toFinset _).mp hP₁
    obtain ⟨Q₂, hQ₂, rfl⟩ := (Set.Finite.mem_toFinset _).mp hP₂
    have hmap := Ideal.map_mono (f := TauCeti.dehomogenize (R := k) 0) hle
    dsimp only [pull] at hmap
    simp only [Ideal.map_dehomogenize_homogenization] at hmap
    have hL_le : Q₁.comap (Ideal.Quotient.mk (Ij (Fin.last t))) ≤
        Q₂.comap (Ideal.Quotient.mk (Ij (Fin.last t))) := by
      intro y hy
      obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers u) y
      have hmul : algebraMap R L p = algebraMap R L m.1 * IsLocalization.mk' L p m :=
        (IsLocalization.mk'_spec' L p m).symm
      have hp1 : p ∈ Q₁.comap ((Ideal.Quotient.mk (Ij (Fin.last t))).comp (algebraMap R L)) := by
        change Ideal.Quotient.mk (Ij (Fin.last t)) (algebraMap R L p) ∈ Q₁
        rw [hmul, map_mul]
        exact Q₁.mul_mem_left _ hy
      have hp2 : Ideal.Quotient.mk (Ij (Fin.last t)) (algebraMap R L p) ∈ Q₂ := hmap hp1
      rw [hmul, map_mul] at hp2
      have hunit : IsUnit (Ideal.Quotient.mk (Ij (Fin.last t)) (algebraMap R L m.1)) :=
        (IsLocalization.map_units L m).map _
      obtain ⟨v, hv⟩ := hunit.exists_left_inv
      have hres := Q₂.mul_mem_left v hp2
      change Ideal.Quotient.mk (Ij (Fin.last t)) (IsLocalization.mk' L p m) ∈ Q₂
      rwa [← mul_assoc, hv, one_mul] at hres
    have hQ_le : Q₁ ≤ Q₂ := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hL_le hx
    have hQ_eq : Q₁ = Q₂ := le_antisymm hQ_le (hQ₂.2 ⟨hQ₁.1.1, bot_le⟩ hQ_le)
    rw [hQ_eq]
  have hS_dim : ∀ P ∈ Sj (Fin.last t),
      (((M - t) + 1 : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ P.toIdeal) := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hP
    let q := Q.comap ((Ideal.Quotient.mk (Ij (Fin.last t))).comp (algebraMap R L))
    have _ : q.IsPrime := Ideal.IsPrime.comap _ (hK := hQ.1.1)
    have h1 := ringKrullDim_quotient_homogenization_ge (k := k) 0 q
    have h2 : ringKrullDim (Aj (Fin.last t) ⧸ Q) ≤ ringKrullDim (R ⧸ q) := by
      let ψ : R ⧸ q →+* Aj (Fin.last t) ⧸ Q :=
        Ideal.Quotient.lift q ((Ideal.Quotient.mk Q).comp
          ((Ideal.Quotient.mk (Ij (Fin.last t))).comp (algebraMap R L))) fun _ hx ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hψ_inj : Function.Injective (PrimeSpectrum.comap ψ) := by
        intro P₁ P₂ heq
        have hcomap : P₁.asIdeal.comap ψ = P₂.asIdeal.comap ψ :=
          congrArg PrimeSpectrum.asIdeal heq
        have hu_unit : IsUnit (ψ (Ideal.Quotient.mk q u)) :=
          (IsLocalization.Away.algebraMap_isUnit (S := L) u).map
            ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk (Ij (Fin.last t))))
        have hmem_iff : ∀ (I : Ideal (Aj (Fin.last t) ⧸ Q)) (z : Aj (Fin.last t) ⧸ Q),
            z ∈ I ↔ ∃ (p : R) (n : ℕ), z * ψ (Ideal.Quotient.mk q u) ^ n =
              ψ (Ideal.Quotient.mk q p) ∧ Ideal.Quotient.mk q p ∈ I.comap ψ := by
          intro I z
          constructor
          · intro hz
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨⟨p, m⟩, hy⟩ := IsLocalization.mk'_surjective (.powers u) y
            obtain ⟨n, hn⟩ := m.2
            change u ^ n = m.1 at hn
            have hspec : y * algebraMap R L (u ^ n) = algebraMap R L p := by
              rw [← hy, mul_comm, hn]
              exact IsLocalization.mk'_spec' L p m
            have h1 := congrArg ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk (Ij (Fin.last t))))
              hspec
            have h2 : Ideal.Quotient.mk Q (Ideal.Quotient.mk (Ij (Fin.last t)) y) *
                ψ (Ideal.Quotient.mk q u) ^ n = ψ (Ideal.Quotient.mk q p) := by
              simpa only [ψ, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul, map_pow] using h1
            exact ⟨p, n, h2, by rw [Ideal.mem_comap, ← h2]; exact I.mul_mem_right _ hz⟩
          · rintro ⟨p, n, hmul, hp⟩
            have hpI : ψ (Ideal.Quotient.mk q p) ∈ I := hp
            rw [← hmul] at hpI
            obtain ⟨v, hv⟩ := (hu_unit.pow n).exists_right_inv
            have h3 := I.mul_mem_right v hpI
            rwa [mul_assoc, hv, mul_one] at h3
        apply PrimeSpectrum.ext
        ext z
        rw [hmem_iff P₁.asIdeal z, hmem_iff P₂.asIdeal z, hcomap]
      exact Order.krullDim_le_of_strictMono _
        ((show Monotone (PrimeSpectrum.comap ψ) from
          fun _ _ h ↦ Ideal.comap_mono h).strictMono_of_injective hψ_inj)
    have hdimQ := hdim_min (Fin.last t) Q hQ
    simp only [Fin.val_last] at hdimQ
    have h3 : ((M - t : ℕ) : WithBot ℕ∞) + 1 ≤ ringKrullDim (R ⧸ q) + 1 := by
      rw [← hdimQ]
      exact add_le_add h2 le_rfl
    have h4 : (((M - t) + 1 : ℕ) : WithBot ℕ∞) = ((M - t : ℕ) : WithBot ℕ∞) + 1 := by
      push_cast; rfl
    exact h4.le.trans (h3.trans h1)
  obtain ⟨A, hA⟩ := finrank_quotientPiece_biInf_ge (Sj (Fin.last t)) hS_prime hS_incomp hS_dim
  have hcard_S : Nat.card (minimalPrimes (Aj (Fin.last t))) = (Sj (Fin.last t)).card := by
    have _ := hnoeth (Fin.last t)
    have hfin := minimalPrimes.finite_of_isNoetherianRing (Aj (Fin.last t))
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_image_of_injOn (f := pull (Fin.last t)) (by
        intro Q₁ hQ₁ Q₂ hQ₂
        exact hpull_inj (Fin.last t) ((Set.Finite.mem_toFinset _).mp hQ₁)
          ((Set.Finite.mem_toFinset _).mp hQ₂))]
    congr 1
    ext P
    simp [Sj]
  rw [hcard_S]
  refine le_of_forall_mul_choose_le (M := M) (D := A + t + ∑ i : Fin t, δ i) fun N ↦ ?_
  have hiter_mul : ∀ (k C : ℕ) (f : ℕ → ℕ) (n : ℕ),
      C * partialSum^[k] f n = partialSum^[k] (fun m ↦ C * f m) n := by
    intro k C f n
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [partialSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ ih m
  have hlo : (Sj (Fin.last t)).card * (N + M).choose M ≤
      partialSum^[t] (hj (Fin.last t)) (N + A + t) := by
    let base : ℕ → ℕ := fun n ↦ if A ≤ n then (n - A + (M - t)).choose (M - t) else 0
    have hbase : ∀ n, (n + (M - t)).choose (M - t) ≤ base (n + A) := fun n ↦ by
      simp [base]
    have hch := iterPartialSum_choose_le t (M - t) A hbase N
    have hMt : M - t + t = M := Nat.sub_add_cancel ht
    rw [hMt] at hch
    calc (Sj (Fin.last t)).card * (N + M).choose M
        ≤ (Sj (Fin.last t)).card * partialSum^[t] base (N + A + t) :=
          Nat.mul_le_mul_left _ hch
      _ = partialSum^[t] (fun n ↦ (Sj (Fin.last t)).card * base n) (N + A + t) :=
          hiter_mul t _ base (N + A + t)
      _ ≤ partialSum^[t] (hj (Fin.last t)) (N + A + t) := by
          refine iterPartialSum_mono t (fun n ↦ ?_) (N + A + t)
          dsimp only [base]
          split_ifs with hAn
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hAn
            simpa [Nat.add_sub_cancel] using hA m
          · simp
  have hhi := hiter t le_rfl (N + A + t)
  simp only [Fin.eta] at hhi
  change partialSum^[t] (hj (Fin.last t)) (N + A + t) ≤ _ at hhi
  have hbound : (Sj (Fin.last t)).card * (N + M).choose M ≤
      (∏ j : Fin t, δ j) * (N + (A + t + ∑ i : Fin t, δ i) + M).choose M := by
    refine hlo.trans (hhi.trans_eq ?_)
    congr 1; congr 1; omega
  exact hbound

end Bezout

end Papers.arxiv_2608_28311
