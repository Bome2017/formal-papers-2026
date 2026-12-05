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

public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Artinian.Ring
public import Papers.arxiv_2608_14411.GeneralNoetherian
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.NonLocalRing
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Artinian, Gorenstein Artinian, and Modular Coefficient Criteria

Formalizes Section 3 of Goswami and Mesiti, *Detecting Essential Ideals in Polynomial Rings*
(`arXiv:2608.14411`):
- characterization of essential ideals in `MvPolynomial Λ R` over an Artinian ring `R` via the
  socle `TauCeti.socle R R`;
- comparison of associated primes and maximal ideals and the maximal-annihilator decomposition of
  `TauCeti.socle R R`;
- specialization to Artinian local rings and the equivalence
  `Ann_R(c(f)) ∈ Ass(R) ↔ c(f) ≤ Ann_R(𝔪)` (Section 3 Proposition);
- single-principal-ideal detection over Gorenstein Artinian local rings, finite product
  decomposition of polynomial essentiality, global Gorenstein Artinian rings, and modular rings
  `ZMod n`.

## Main declarations

* `Papers.arxiv_2608_14411.socle_eq_socle_jacobson_of_isArtinianRing`:
  identification of `TauCeti.socle R R` with `(Ring.jacobson R).socle R` for Artinian `R`.
* `Papers.arxiv_2608_14411.isEssential_iff_forall_contentIdeal_le_socle`:
  Artinian socle essentiality criterion.
* `Papers.arxiv_2608_14411.associatedPrimes_eq_setOf_isMaximal_of_isArtinianRing`,
  `Papers.arxiv_2608_14411.socle_eq_iSup_annihilator_isMaximal`:
  associated-prime and maximal-annihilator decompositions.
* `Papers.arxiv_2608_14411.isEssential_iff_forall_contentIdeal_le_annihilator_maximalIdeal`,
  `Papers.arxiv_2608_14411.annihilator_contentIdeal_mem_ass_iff_le_annihilator_maximalIdeal`:
  Artinian local essentiality criterion and test-class equivalence.
* `Papers.arxiv_2608_14411.isEssential_iff_inf_span_C_ne_bot_of_isGorensteinArtin`:
  Gorenstein Artinian local single-generator criterion.
* `Papers.arxiv_2608_14411.mvPolynomialPiRingEquiv`,
  `Papers.arxiv_2608_14411.isEssential_pi_mvPolynomial_iff`,
  `Papers.arxiv_2608_14411.isEssential_iff_forall_map_proj_of_ringEquiv_pi`:
  product decomposition of polynomial essentiality.
* `Papers.arxiv_2608_14411.exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin`,
  `Papers.arxiv_2608_14411.isEssential_iff_forall_inf_span_C_idem_mul_ne_bot`:
  global Gorenstein Artinian socle generator and essentiality criterion.
* `Papers.arxiv_2608_14411.isEssential_zmod_iff`:
  prime-factor essentiality criterion over `ZMod n`.

## Source correspondence

* `arxiv_version.tex`:
  * `\label{theorartinian}`: `socle_eq_socle_jacobson_of_isArtinianRing`,
    `isEssential_iff_forall_contentIdeal_le_socle`.
  * `\label{remcompareconditionsii}`: `associatedPrimes_eq_setOf_isMaximal_of_isArtinianRing`,
    `socle_eq_iSup_annihilator_isMaximal`.
  * `\label{corollartinianlocal}`:
    `isEssential_iff_forall_contentIdeal_le_annihilator_maximalIdeal`,
    `annihilator_contentIdeal_mem_ass_iff_le_annihilator_maximalIdeal`.
  * `\label{theorgorensteinartinianlocal}`:
    `isEssential_iff_inf_span_C_ne_bot_of_isGorensteinArtin`.
  * `\label{lemfiniteproductdecomp}`: `mvPolynomialPiRingEquiv`,
    `isEssential_pi_mvPolynomial_iff`, `isEssential_iff_forall_map_proj_of_ringEquiv_pi`.
  * `\label{remgenofsocle}` and `\label{corgorensteinartinian}`:
    `exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin`,
    `isEssential_iff_forall_inf_span_C_idem_mul_ne_bot`.
  * `\label{cormodularnumbers}`: `isEssential_zmod_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2608_14411

section ArtinianCoefficients

variable {R Λ : Type*} [CommRing R]

/-- In a commutative Artinian ring `R`, the module socle `TauCeti.socle R R` coincides with
the Jacobson-radical socle `(Ring.jacobson R).socle R`. -/
theorem socle_eq_socle_jacobson_of_isArtinianRing [IsArtinianRing R] :
    TauCeti.socle R R = (Ring.jacobson R).socle R := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.socle_le fun S hS x hx a ha ↦ ?_
    have hm : (Module.annihilator R S).IsMaximal := IsSimpleModule.annihilator_isMaximal
    have hle : Ring.jacobson R ≤ Module.annihilator R S := Ring.jacobson_le_of_isMaximal _
    exact congrArg Subtype.val (Module.mem_annihilator.mp (hle ha) ⟨x, hx⟩)
  · intro x hx
    have hker : Ring.jacobson R ≤ LinearMap.ker (LinearMap.toSpanSingleton R R x) := by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hx a ha
    have hss_quot : IsSemisimpleModule R (R ⧸ Ring.jacobson R) := by
      have hjac : Ring.jacobson R = nilradical R := by
        rw [Ring.jacobson_eq_sInf_isMaximal, nilradical, Ideal.radical_eq_sInf]
        congr 1
        ext p
        exact ⟨fun hp ↦ ⟨bot_le, hp.isPrime⟩,
          fun ⟨_, hp⟩ ↦ (IsArtinianRing.isPrime_iff_isMaximal p).mp hp⟩
      let e1 : (R ⧸ Ring.jacobson R) ≃ₗ[R] (R ⧸ nilradical R) :=
        Submodule.quotEquivOfEq _ _ hjac
      let e2 : (R ⧸ nilradical R) ≃ₗ[R] ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal :=
        (IsArtinianRing.quotNilradicalEquivPi R).toLinearEquiv
      have hsimp_i : ∀ I : MaximalSpectrum R, IsSimpleModule R (R ⧸ I.asIdeal) := fun I ↦
        isSimpleModule_iff_quot_maximal.mpr ⟨I.asIdeal, I.isMaximal, ⟨LinearEquiv.refl R _⟩⟩
      have hss_pi : IsSemisimpleModule R (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal) := by
        classical
        have _ : Finite (MaximalSpectrum R) :=
          Finite.of_injective (fun I : MaximalSpectrum R ↦ I.toPrimeSpectrum)
            fun I J h ↦ MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h)
        let _ := Fintype.ofFinite (MaximalSpectrum R)
        refine isSemisimpleModule_of_isSemisimpleModule_submodule'
          (p := fun I : MaximalSpectrum R ↦
            LinearMap.range (LinearMap.single R (fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I))
          (fun I ↦ ?_) ?_
        · have : IsSimpleModule R (LinearMap.range
              (LinearMap.single R (fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I)) :=
            (LinearEquiv.ofInjective
              (LinearMap.single R (fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I)
              (Pi.single_injective (ι := MaximalSpectrum R)
                (M := fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I)).isSimpleModule_iff.mp
              (hsimp_i I)
          exact inferInstance
        · rw [eq_top_iff]
          intro y _
          have hy_sum : y = ∑ I : MaximalSpectrum R,
              LinearMap.single R (fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I (y I) := by
            ext J
            simp [Finset.sum_apply]
          rw [hy_sum]
          exact Submodule.sum_mem _ fun I _ ↦
            le_iSup (fun I : MaximalSpectrum R ↦
              LinearMap.range (LinearMap.single R (fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I))
              I ⟨y I, rfl⟩
      exact (e1.trans e2).isSemisimpleModule_iff.mpr hss_pi
    let g : R →ₗ[R] Submodule.span R ({x} : Set R) :=
      (LinearMap.toSpanSingleton R R x).codRestrict (Submodule.span R ({x} : Set R))
        fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
    let f : (R ⧸ Ring.jacobson R) →ₗ[R] Submodule.span R ({x} : Set R) :=
      Submodule.liftQ (Ring.jacobson R) g fun a ha ↦ Subtype.ext (hker ha)
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨Submodule.Quotient.mk r, Subtype.ext rfl⟩
    have hss_span : IsSemisimpleModule R (Submodule.span R ({x} : Set R)) := by
      have hss_range : IsSemisimpleModule R (LinearMap.range f) :=
        (f.quotKerEquivRange.isSemisimpleModule_iff).mp inferInstance
      have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
      exact ((LinearEquiv.ofTop (LinearMap.range f) htop).isSemisimpleModule_iff).mp hss_range
    exact (TauCeti.le_socle_iff_isSemisimpleModule.mpr hss_span)
      (Submodule.mem_span_singleton_self x)

private lemma exists_pow_jacobson_mul_ne_bot_and_succ_eq_bot [IsArtinianRing R]
    {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ k : ℕ, Ring.jacobson R ^ k * I ≠ ⊥ ∧ Ring.jacobson R ^ (k + 1) * I = ⊥ := by
  classical
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson R
  have hzero : ∃ n : ℕ, Ring.jacobson R ^ n * I = ⊥ :=
    ⟨N, by rw [hN, Ideal.zero_eq_bot, Submodule.bot_mul]⟩
  let n₀ := Nat.find hzero
  have hn₀ : Ring.jacobson R ^ n₀ * I = ⊥ := Nat.find_spec hzero
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have h0' : n₀ = 0 := by omega
    rw [h0', pow_zero, one_mul] at hn₀
    exact hI hn₀
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₀ ≠ 0)
  refine ⟨k, ?_, by rw [← Nat.succ_eq_add_one, ← hk]; exact hn₀⟩
  apply Nat.find_min hzero
  omega

/-- **Artinian Socle Criterion**: let `R` be a nonzero commutative
Artinian ring and `E` an ideal of `P = MvPolynomial Λ R`. Then `E` is essential in `P` if and only
if `E ≠ ⊥` and `E ⊓ Ideal.span {f} ≠ ⊥` for all nonzero `f : MvPolynomial Λ R` with
`f.contentIdeal ≤ TauCeti.socle R R`. -/
theorem isEssential_iff_forall_contentIdeal_le_socle [IsArtinianRing R] [Nontrivial R]
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal ≤ TauCeti.socle R R → E ⊓ Ideal.span {f} ≠ ⊥ := by
  refine ⟨fun hE ↦ ?_, fun ⟨hE0, hsoc⟩ ↦ ?_⟩
  · obtain ⟨hE0, hprin⟩ := (isEssential_ideal_iff_forall_ne_bot_span_singleton E).mp hE
    exact ⟨hE0, fun f hf0 _ ↦ hprin f hf0⟩
  · rw [isEssential_iff_forall_annihilator_contentIdeal_ne_bot]
    refine ⟨hE0, fun g hg0 _ ↦ ?_⟩
    have hc_ne : g.contentIdeal ≠ ⊥ := MvPolynomial.contentIdeal_eq_bot_iff.not.mpr hg0
    obtain ⟨k, hk_ne, hk_succ⟩ := exists_pow_jacobson_mul_ne_bot_and_succ_eq_bot hc_ne
    have hex_m : ∃ m ∈ Ring.jacobson R ^ k, m • g ≠ 0 := by
      by_contra! hall
      apply hk_ne
      rw [eq_bot_iff, Ideal.mul_le]
      intro m hm c hc
      rw [Submodule.mem_bot]
      have hmg : m • g = 0 := hall m hm
      have hmem := MvPolynomial.mem_annihilator_contentIdeal_iff.mpr hmg
      simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hmem c hc
    obtain ⟨m, hm_pow, hmg0⟩ := hex_m
    have hmg_soc : (m • g).contentIdeal ≤ TauCeti.socle R R := by
      rw [socle_eq_socle_jacobson_of_isArtinianRing]
      intro y hy a ha
      rw [smul_eq_mul]
      have hprod : a * y ∈ Ring.jacobson R ^ (k + 1) * g.contentIdeal := by
        rw [pow_succ', mul_assoc]
        apply Ideal.mul_mem_mul ha
        rw [MvPolynomial.contentIdeal_smul] at hy
        exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hm_pow) hy
      rw [hk_succ, Submodule.mem_bot] at hprod
      exact hprod
    have hmg_mem : m • g ∈ Ideal.span ({g} : Set (MvPolynomial Λ R)) := by
      rw [smul_eq_C_mul]
      exact Ideal.mem_span_singleton.mpr ⟨C m, mul_comm _ _⟩
    have hle : E ⊓ Ideal.span ({m • g} : Set (MvPolynomial Λ R)) ≤
        E ⊓ Ideal.span ({g} : Set (MvPolynomial Λ R)) :=
      inf_le_inf_left E ((Ideal.span_singleton_le_iff_mem _).mpr hmg_mem)
    intro hbot
    apply hsoc (m • g) hmg0 hmg_soc
    rw [eq_bot_iff]
    exact hle.trans hbot.le

/-- **Associated Primes of Artinian Rings**: in a commutative
Artinian ring `R`, `associatedPrimes R R` coincides with the set of maximal ideals of `R`. -/
theorem associatedPrimes_eq_setOf_isMaximal_of_isArtinianRing [IsArtinianRing R] :
    associatedPrimes R R = {m : Ideal R | m.IsMaximal} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ (IsArtinianRing.isPrime_iff_isMaximal p).mp hp.isPrime, fun hmax ↦ ?_⟩
  have hmin : p ∈ minimalPrimes R := by
    refine ⟨⟨hmax.isPrime, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
    have hqmax : q.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal q).mp hq
    exact (hqmax.eq_of_le hmax.ne_top hqp).ge
  have hsub := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R
  have hann : Module.annihilator R R = ⊥ := by
    ext r
    simp only [Module.mem_annihilator, Submodule.mem_bot, smul_eq_mul]
    exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩
  rw [hann] at hsub
  exact hsub hmin

/-- **Maximal-Annihilator Decomposition of the Socle**: in a
commutative Artinian ring `R`, `TauCeti.socle R R` equals the supremum of the annihilators of
maximal ideals of `R`. -/
theorem socle_eq_iSup_annihilator_isMaximal [IsArtinianRing R] :
    TauCeti.socle R R = ⨆ (m : Ideal R) (_ : m.IsMaximal), m.annihilator := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.socle_le fun S hS ↦ ?_
    have hm : (Module.annihilator R S).IsMaximal := IsSimpleModule.annihilator_isMaximal
    refine le_iSup₂_of_le (Module.annihilator R S) hm ?_
    intro x hx
    rw [Submodule.mem_annihilator]
    intro a ha
    have h0 := Module.mem_annihilator.mp ha ⟨x, hx⟩
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact congrArg Subtype.val h0
  · refine iSup₂_le fun m hm x hx ↦ ?_
    rw [socle_eq_socle_jacobson_of_isArtinianRing]
    intro a ha
    rw [Ring.jacobson_eq_sInf_isMaximal] at ha
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact Submodule.mem_annihilator.mp hx a (sInf_le (s := {J : Ideal R | J.IsMaximal}) hm ha)

/-- **Artinian Local Essentiality Criterion**: let `R` be a
commutative Artinian local ring with maximal ideal `𝔪`. An ideal `E` of `P = MvPolynomial Λ R` is
essential if and only if `E ≠ ⊥` and `E ⊓ Ideal.span {f} ≠ ⊥` for all nonzero
`f : MvPolynomial Λ R` with `f.contentIdeal ≤ (IsLocalRing.maximalIdeal R).annihilator`. -/
theorem isEssential_iff_forall_contentIdeal_le_annihilator_maximalIdeal [IsLocalRing R]
    [IsArtinianRing R] (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal ≤ (IsLocalRing.maximalIdeal R).annihilator → E ⊓ Ideal.span {f} ≠ ⊥ := by
  rw [isEssential_iff_forall_contentIdeal_le_socle,
    ← IsLocalRing.socle_maximalIdeal_eq_socle R R, Ideal.socle_self_eq_annihilator]

/-- **Artinian Local Test-Class Equivalence (Section 3 Proposition)**: let `R` be a commutative
Artinian local ring with maximal ideal `𝔪` and `f : MvPolynomial Λ R` with `f ≠ 0`. Then
`f.contentIdeal.annihilator ∈ associatedPrimes R R` if and only if
`f.contentIdeal ≤ (IsLocalRing.maximalIdeal R).annihilator`. -/
theorem annihilator_contentIdeal_mem_ass_iff_le_annihilator_maximalIdeal [IsLocalRing R]
    [IsArtinianRing R] {f : MvPolynomial Λ R} (hf0 : f ≠ 0) :
    f.contentIdeal.annihilator ∈ associatedPrimes R R ↔
      f.contentIdeal ≤ (IsLocalRing.maximalIdeal R).annihilator := by
  rw [associatedPrimes_eq_setOf_isMaximal_of_isArtinianRing, Set.mem_ofPred_eq]
  refine ⟨fun hmax ↦ ?_, fun hle ↦ ?_⟩
  · have hm : f.contentIdeal.annihilator = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal hmax
    rw [← hm]
    exact Ideal.le_annihilator_annihilator _
  · have hle' : IsLocalRing.maximalIdeal R ≤ f.contentIdeal.annihilator :=
      (Ideal.le_annihilator_iff_le_annihilator).mpr hle
    have hne_top : f.contentIdeal.annihilator ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ f.contentIdeal.annihilator := htop ▸ trivial
      rw [MvPolynomial.mem_annihilator_contentIdeal_iff, one_smul] at h1
      exact hf0 h1
    have heq : f.contentIdeal.annihilator = IsLocalRing.maximalIdeal R :=
      ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hne_top hle').symm
    rw [heq]
    exact IsLocalRing.maximalIdeal.isMaximal R

end ArtinianCoefficients

section GorensteinArtinianLocal

variable {R Λ : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]

omit [IsArtinianRing R] in
private lemma annihilator_span_singleton_eq_maximalIdeal_of_mem_socle {s : R}
    (hs_mem : s ∈ (IsLocalRing.maximalIdeal R).socle R) (hs0 : s ≠ 0) :
    (Ideal.span ({s} : Set R)).annihilator = IsLocalRing.maximalIdeal R := by
  refine ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le ?_ ?_).symm
  · intro htop
    have h1 : (1 : R) ∈ (Ideal.span ({s} : Set R)).annihilator := htop ▸ trivial
    have h1s := Submodule.mem_annihilator.mp h1 s (Ideal.mem_span_singleton_self s)
    rw [smul_eq_mul, one_mul] at h1s
    exact hs0 h1s
  · intro m hm
    rw [Submodule.mem_annihilator]
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [smul_eq_mul]
    have hms : m * s = 0 := by
      simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hs_mem m hm
    calc m * (s * r) = (m * s) * r := by ring
      _ = 0 := by rw [hms, zero_mul]

omit [IsLocalRing R] [IsArtinianRing R] in
private lemma exists_smul_eq_of_contentIdeal_le_span_singleton {s : R}
    {f : MvPolynomial Λ R} (hf : f.contentIdeal ≤ Ideal.span ({s} : Set R)) :
    ∃ h : MvPolynomial Λ R, s • h = f := by
  classical
  have hcoeff : ∀ m : Λ →₀ ℕ, ∃ c : R, s * c = f.coeff m := fun m ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hf (f.coeff_mem_contentIdeal m))
    exact ⟨c, hc.symm⟩
  choose c hc using hcoeff
  refine ⟨∑ m ∈ f.support, monomial m (c m), ?_⟩
  ext m
  rw [coeff_smul, coeff_sum]
  by_cases hm_supp : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp [coeff_monomial, smul_eq_mul, hc m]
    · intro k _ hkm
      simp [coeff_monomial, hkm]
    · intro hnot
      exact absurd hm_supp hnot
  · rw [Finset.sum_eq_zero]
    · simp [notMem_support_iff.mp hm_supp]
    · intro k hk
      have hkm : k ≠ m := fun h ↦ hm_supp (h ▸ hk)
      simp [coeff_monomial, hkm]

omit [IsArtinianRing R] in
private lemma map_quotient_mk_ne_zero_of_smul_ne_zero {s : R}
    (hs_mem : s ∈ (IsLocalRing.maximalIdeal R).socle R) {g : MvPolynomial Λ R}
    (hsg : s • g ≠ 0) :
    MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) g ≠ 0 := by
  intro hmap
  apply hsg
  ext m
  rw [coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hm_quot : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (g.coeff m) = 0 := by
    simpa [coeff_map] using congr_arg (fun q ↦ q.coeff m) hmap
  have hm_mem : g.coeff m ∈ IsLocalRing.maximalIdeal R :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hm_quot
  have h0 := Ideal.mem_socle_iff.mp hs_mem (g.coeff m) hm_mem
  simpa [smul_eq_mul, mul_comm] using h0

/-- **Gorenstein Artinian Local Single-Generator Criterion**: let `(R, 𝔪)` be an Artinian local
ring whose socle is
generated by a single element `s : R` (`Ideal.span {s} = TauCeti.socle R R`), as holds for every
Gorenstein Artinian local ring. For an ideal `E` of `P = MvPolynomial Λ R`, `E` is essential in `P`
if and only if `E ⊓ Ideal.span {C s} ≠ ⊥`. -/
theorem isEssential_iff_inf_span_C_ne_bot_of_isGorensteinArtin
    {s : R} (hs : Ideal.span ({s} : Set R) = TauCeti.socle R R)
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ⊓ Ideal.span {C s} ≠ ⊥ := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Set.singleton_zero, Ideal.span_zero] at hs
    have hbot : TauCeti.socle R R = ⊥ := hs.symm
    rw [← IsLocalRing.socle_maximalIdeal_eq_socle R R,
      Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing] at hbot
    exact not_subsingleton R hbot
  have hs_mem : s ∈ (IsLocalRing.maximalIdeal R).socle R := by
    rw [IsLocalRing.socle_maximalIdeal_eq_socle R R, ← hs]
    exact Ideal.mem_span_singleton_self s
  refine ⟨fun hE ↦ ?_, fun hEs ↦ ?_⟩
  · have hCs : (C s : MvPolynomial Λ R) ≠ 0 := by
      intro h
      rw [← map_zero C] at h
      exact hs0 (MvPolynomial.C_injective Λ R h)
    exact ((isEssential_ideal_iff_forall_ne_bot_span_singleton E).mp hE).2 (C s) hCs
  · have hE0 : E ≠ ⊥ := fun h0 ↦ hEs (by simp [h0])
    rw [isEssential_iff_forall_contentIdeal_le_annihilator_maximalIdeal]
    refine ⟨hE0, fun f hf0 hf_le ↦ ?_⟩
    have hf_span : f.contentIdeal ≤ Ideal.span ({s} : Set R) := by
      rwa [hs, ← IsLocalRing.socle_maximalIdeal_eq_socle R R, Ideal.socle_self_eq_annihilator]
    obtain ⟨h, rfl⟩ := exists_smul_eq_of_contentIdeal_le_span_singleton hf_span
    obtain ⟨e, he_mem, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEs
    obtain ⟨heE, he_span⟩ := Submodule.mem_inf.mp he_mem
    obtain ⟨g, hg_eq⟩ := Ideal.mem_span_singleton.mp he_span
    have hsg_eq : s • g = e := by
      rw [smul_eq_C_mul, hg_eq]
    have hsg0 : s • g ≠ 0 := hsg_eq ▸ he0
    let π : MvPolynomial Λ R →+* MvPolynomial Λ (R ⧸ IsLocalRing.maximalIdeal R) :=
      MvPolynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))
    have hπg : π g ≠ 0 := map_quotient_mk_ne_zero_of_smul_ne_zero hs_mem hsg0
    have hπh : π h ≠ 0 := map_quotient_mk_ne_zero_of_smul_ne_zero hs_mem hf0
    have hπgh : π (g * h) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hπg hπh
    have hgh_not_mem : ∃ m : Λ →₀ ℕ, (g * h).coeff m ∉ IsLocalRing.maximalIdeal R := by
      by_contra! hall
      apply hπgh
      ext m
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem.mpr (hall m), AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
    obtain ⟨m, hm_not⟩ := hgh_not_mem
    have hann_s : (Ideal.span ({s} : Set R)).annihilator = IsLocalRing.maximalIdeal R :=
      annihilator_span_singleton_eq_maximalIdeal_of_mem_socle hs_mem hs0
    have hsgh0 : s * (g * h).coeff m ≠ 0 := by
      intro h0
      apply hm_not
      rw [← hann_s, Submodule.mem_annihilator]
      intro y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [smul_eq_mul]
      calc (g * h).coeff m * (s * r) = (s * (g * h).coeff m) * r := by ring
        _ = 0 := by rw [h0, zero_mul]
    have heh_ne : e * h ≠ 0 := by
      intro h0
      apply hsgh0
      have hcoeff0 : (e * h).coeff m = 0 := by
        rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [← hsg_eq, smul_mul_assoc, coeff_smul, smul_eq_mul] at hcoeff0
      exact hcoeff0
    have heh_mem : e * h ∈ E ⊓ Ideal.span ({s • h} : Set (MvPolynomial Λ R)) := by
      refine ⟨E.mul_mem_right h heE, Ideal.mem_span_singleton.mpr ⟨g, ?_⟩⟩
      calc e * h = (s • g) * h := by rw [hsg_eq]
        _ = s • (g * h) := smul_mul_assoc s g h
        _ = s • (h * g) := by rw [mul_comm g h]
        _ = s • h * g := (smul_mul_assoc s h g).symm
    intro hbot
    rw [hbot, Submodule.mem_bot] at heh_mem
    exact heh_ne heh_mem

end GorensteinArtinianLocal

section FiniteProductsAndZMod

/-- Canonical ring isomorphism `MvPolynomial Λ (∀ i, R i) ≃+* ∀ i, MvPolynomial Λ (R i)` for a
finite family of commutative rings `R i`. -/
noncomputable def mvPolynomialPiRingEquiv {ι : Type*} [Finite ι] (Λ : Type*)
    (R : ι → Type*) [∀ i, CommRing (R i)] :
    MvPolynomial Λ (∀ i, R i) ≃+* ∀ i, MvPolynomial Λ (R i) where
  toFun p i := MvPolynomial.map (Pi.evalRingHom R i) p
  invFun q := ∑ m ∈ by
      classical
      let _ := Fintype.ofFinite ι
      exact Finset.univ.biUnion (fun i : ι ↦ (q i).support),
    monomial m (fun i ↦ (q i).coeff m)
  left_inv p := by
    classical
    let _ := Fintype.ofFinite ι
    ext m i
    rw [coeff_sum]
    by_cases hm : m ∈ p.support
    · have hm_mem : m ∈ Finset.univ.biUnion (fun i : ι ↦
          (MvPolynomial.map (Pi.evalRingHom R i) p).support) := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (mem_support_iff.mp hm)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          mem_support_iff.mpr (by simpa [coeff_map] using hj)⟩
      rw [Finset.sum_eq_single m]
      · simp [coeff_monomial, coeff_map]
      · intro k _ hkm
        simp [coeff_monomial, hkm]
      · intro hnot
        exact absurd hm_mem hnot
    · rw [Finset.sum_eq_zero]
      · simp [notMem_support_iff.mp hm]
      · intro k hk
        have hkm : k ≠ m := by
          rintro rfl
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
          rw [mem_support_iff, coeff_map] at hj
          exact hj (congrFun (notMem_support_iff.mp hm) j)
        simp [coeff_monomial, hkm]
  right_inv q := by
    classical
    let _ := Fintype.ofFinite ι
    ext i m
    rw [coeff_map, coeff_sum, map_sum]
    by_cases hm : m ∈ (q i).support
    · have hm_mem : m ∈ Finset.univ.biUnion (fun j : ι ↦ (q j).support) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩
      rw [Finset.sum_eq_single m]
      · simp [coeff_monomial]
      · intro k _ hkm
        simp [coeff_monomial, hkm]
      · intro hnot
        exact absurd hm_mem hnot
    · rw [Finset.sum_eq_zero]
      · exact (notMem_support_iff.mp hm).symm
      · intro k _
        by_cases hkm' : k = m
        · subst hkm'
          simp [coeff_monomial, notMem_support_iff.mp hm]
        · simp [coeff_monomial, hkm']
  map_mul' p q := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp

/-- **Finite Product Essentiality Decomposition**: for a
finite family of commutative rings `R i` and an ideal `E` of `MvPolynomial Λ (∀ i, R i)`, `E` is
essential if and only if its projection `E.map (MvPolynomial.map (Pi.evalRingHom R i))` is
essential in `MvPolynomial Λ (R i)` for every `i`. -/
theorem isEssential_pi_mvPolynomial_iff {ι : Type*} [Finite ι] (Λ : Type*)
    (R : ι → Type*) [∀ i, CommRing (R i)] (E : Ideal (MvPolynomial Λ (∀ i, R i))) :
    TauCeti.IsEssential (E : Submodule _ _) ↔
      ∀ i : ι, TauCeti.IsEssential
        ((E.map (MvPolynomial.map (Pi.evalRingHom R i))) : Submodule _ _) := by
  classical
  let _ := Fintype.ofFinite ι
  let φ := mvPolynomialPiRingEquiv Λ R
  refine ⟨fun hE i ↦ ?_, fun hall ↦ ?_⟩
  · rw [TauCeti.isEssential_iff]
    intro J_i hEJ
    let J : Ideal (MvPolynomial Λ (∀ i, R i)) :=
      { carrier := {p | MvPolynomial.map (Pi.evalRingHom R i) p ∈ J_i ∧
          ∀ j : ι, j ≠ i → MvPolynomial.map (Pi.evalRingHom R j) p = 0}
        add_mem' := fun ha hb ↦ ⟨by rw [map_add]; exact J_i.add_mem ha.1 hb.1,
          fun j hj ↦ by rw [map_add, ha.2 j hj, hb.2 j hj, add_zero]⟩
        zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
        smul_mem' := fun r p hp ↦ ⟨by
          rw [smul_eq_mul, map_mul]
          exact J_i.smul_mem _ hp.1,
          fun j hj ↦ by rw [smul_eq_mul, map_mul, hp.2 j hj, mul_zero]⟩ }
    have hEJ' : E ⊓ J = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      obtain ⟨hpE, hpJ⟩ := Submodule.mem_inf.mp hp
      have hp_map : MvPolynomial.map (Pi.evalRingHom R i) p ∈
          E.map (MvPolynomial.map (Pi.evalRingHom R i)) ⊓ J_i :=
        ⟨Ideal.mem_map_of_mem _ hpE, hpJ.1⟩
      rw [hEJ, Submodule.mem_bot] at hp_map
      rw [Submodule.mem_bot]
      apply φ.injective
      ext j m
      by_cases hji : j = i
      · subst hji
        simpa [φ, mvPolynomialPiRingEquiv] using congr_arg (fun q ↦ q.coeff m) hp_map
      · simpa [φ, mvPolynomialPiRingEquiv] using congr_arg (fun q ↦ q.coeff m) (hpJ.2 j hji)
    have hJ_bot : J = ⊥ := TauCeti.isEssential_iff.mp hE J hEJ'
    rw [eq_bot_iff]
    intro q hq
    let p : MvPolynomial Λ (∀ i, R i) := φ.symm (Pi.single i q)
    have hp_eval : ∀ j : ι, MvPolynomial.map (Pi.evalRingHom R j) p =
        (Pi.single i q : ∀ j, MvPolynomial Λ (R j)) j := fun j ↦ by
      have hφp : φ p = Pi.single i q := φ.apply_symm_apply _
      exact congrFun hφp j
    have hpJ : p ∈ J := ⟨by simpa [hp_eval i] using hq,
      fun j hj ↦ by simp [hp_eval j, Pi.single_eq_of_ne hj]⟩
    rw [hJ_bot, Submodule.mem_bot] at hpJ
    have hq0 : (Pi.single i q : ∀ j, MvPolynomial Λ (R j)) i = 0 := by
      rw [← hp_eval i, hpJ, map_zero]
    simpa using hq0
  · rw [TauCeti.isEssential_iff]
    intro J hEJ
    rw [eq_bot_iff]
    intro x hxJ
    rw [Submodule.mem_bot]
    apply φ.injective
    ext i m
    have hEi := hall i
    let J_i : Ideal (MvPolynomial Λ (R i)) := Ideal.map (MvPolynomial.map (Pi.evalRingHom R i)) J
    have hEJ_i : E.map (MvPolynomial.map (Pi.evalRingHom R i)) ⊓ J_i = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨hyE, hyJ⟩ := Submodule.mem_inf.mp hy
      have hsurj : Function.Surjective (MvPolynomial.map (Pi.evalRingHom R i)) := fun z ↦
        ⟨φ.symm (Pi.single i z), by
          have hφz : φ (φ.symm (Pi.single i z)) = Pi.single i z := φ.apply_symm_apply _
          simpa [φ, mvPolynomialPiRingEquiv] using congrFun hφz i⟩
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hyE hyJ
      obtain ⟨p, hpE, rfl⟩ := hyE
      obtain ⟨q, hqJ, hqp⟩ := hyJ
      let w : MvPolynomial Λ (∀ i, R i) := C (Pi.single i 1) * p
      have hwE : w ∈ E := E.mul_mem_left _ hpE
      have hw_eq : w = C (Pi.single i 1) * q := by
        apply φ.injective
        ext j k
        by_cases hji : j = i
        · subst hji
          have h1 : MvPolynomial.map (Pi.evalRingHom R j) w =
              MvPolynomial.map (Pi.evalRingHom R j) p := by
            simp [w, map_mul, map_C]
          have h2 : MvPolynomial.map (Pi.evalRingHom R j) (C (Pi.single j 1) * q) =
              MvPolynomial.map (Pi.evalRingHom R j) q := by
            simp [map_mul, map_C]
          have h12 : MvPolynomial.map (Pi.evalRingHom R j) w =
              MvPolynomial.map (Pi.evalRingHom R j) (C (Pi.single j 1) * q) := by
            rw [h1, h2, hqp]
          simpa [φ, mvPolynomialPiRingEquiv] using congr_arg (fun z ↦ z.coeff k) h12
        · have h1 : MvPolynomial.map (Pi.evalRingHom R j) w = 0 := by
            simp [w, map_mul, map_C, Pi.single_eq_of_ne hji]
          have h2 : MvPolynomial.map (Pi.evalRingHom R j) (C (Pi.single i 1) * q) = 0 := by
            simp [map_mul, map_C, Pi.single_eq_of_ne hji]
          have h12 : MvPolynomial.map (Pi.evalRingHom R j) w =
              MvPolynomial.map (Pi.evalRingHom R j) (C (Pi.single i 1) * q) := by
            rw [h1, h2]
          simpa [φ, mvPolynomialPiRingEquiv] using congr_arg (fun z ↦ z.coeff k) h12
      have hwJ : w ∈ J := by
        rw [hw_eq]
        exact J.smul_mem _ hqJ
      have hw0 : w = 0 := by
        have hmem : w ∈ E ⊓ J := ⟨hwE, hwJ⟩
        rw [hEJ, Submodule.mem_bot] at hmem
        exact hmem
      have hmap0 : MvPolynomial.map (Pi.evalRingHom R i) w = 0 := by rw [hw0, map_zero]
      have hmapw : MvPolynomial.map (Pi.evalRingHom R i) w =
          MvPolynomial.map (Pi.evalRingHom R i) p := by
        simp [w, map_mul, map_C]
      rw [hmapw] at hmap0
      rw [Submodule.mem_bot, hmap0]
    have hJi0 : J_i = ⊥ := TauCeti.isEssential_iff.mp hEi J_i hEJ_i
    have hx_mem : MvPolynomial.map (Pi.evalRingHom R i) x ∈ J_i := Ideal.mem_map_of_mem _ hxJ
    rw [hJi0, Submodule.mem_bot] at hx_mem
    simpa [φ, mvPolynomialPiRingEquiv] using congr_arg (fun z ↦ z.coeff m) hx_mem

/-- **Idempotent-Projection Form of `\label{lemfiniteproductdecomp}`**: given a ring
decomposition `φ : R ≃+* ∀ i, R i` over a finite index type `ι` with orthogonal idempotents
`e i := φ.symm (Pi.single i 1)`, an ideal `E` of `MvPolynomial Λ R` is essential if and only if
for every `i`, `E.map (MvPolynomial.map ((Pi.evalRingHom R i).comp φ.toRingHom))` is essential in
`MvPolynomial Λ (R i)`. -/
theorem isEssential_iff_forall_map_proj_of_ringEquiv_pi {ι R : Type*} [Finite ι] [CommRing R]
    {Ri : ι → Type*} [∀ i, CommRing (Ri i)] (φ : R ≃+* ∀ i, Ri i) (Λ : Type*)
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule _ _) ↔
      ∀ i : ι, TauCeti.IsEssential
        ((E.map (MvPolynomial.map ((Pi.evalRingHom Ri i).comp φ.toRingHom))) :
          Submodule _ _) := by
  let ψ : MvPolynomial Λ R ≃+* MvPolynomial Λ (∀ i, Ri i) := MvPolynomial.mapEquiv Λ φ
  have hiff : TauCeti.IsEssential (E : Submodule _ _) ↔
      TauCeti.IsEssential ((E.map ψ.toRingHom) : Submodule _ _) := by
    rw [TauCeti.isEssential_iff, TauCeti.isEssential_iff]
    refine ⟨fun h J hJ ↦ ?_, fun h J hJ ↦ ?_⟩
    · have hpre : E ⊓ Ideal.comap ψ.toRingHom J = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨hxE, hxJ⟩ := Submodule.mem_inf.mp hx
        have hmem : ψ x ∈ E.map ψ.toRingHom ⊓ J := ⟨Ideal.mem_map_of_mem _ hxE, hxJ⟩
        rw [hJ, Submodule.mem_bot] at hmem
        rw [← map_zero ψ] at hmem
        rw [Submodule.mem_bot]
        exact ψ.injective hmem
      have hcomap := h (Ideal.comap ψ.toRingHom J) hpre
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := ψ.surjective y
      have hx : x ∈ Ideal.comap ψ.toRingHom J := hy
      rw [hcomap, Submodule.mem_bot] at hx
      rw [Submodule.mem_bot, hx, map_zero]
    · have hmap : E.map ψ.toRingHom ⊓ Ideal.map ψ.toRingHom J = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨hyE, hyJ⟩ := Submodule.mem_inf.mp hy
        rw [Ideal.mem_map_iff_of_surjective ψ.toRingHom ψ.surjective] at hyE hyJ
        obtain ⟨x1, hx1, rfl⟩ := hyE
        obtain ⟨x2, hx2, hx21⟩ := hyJ
        have hx_eq : x2 = x1 := ψ.injective hx21
        subst hx_eq
        have hmem : x2 ∈ E ⊓ J := ⟨hx1, hx2⟩
        rw [hJ, Submodule.mem_bot] at hmem
        rw [Submodule.mem_bot, hmem, map_zero]
      have hJmap := h (Ideal.map ψ.toRingHom J) hmap
      rw [eq_bot_iff]
      intro x hx
      have hx' : ψ x ∈ Ideal.map ψ.toRingHom J := Ideal.mem_map_of_mem _ hx
      rw [hJmap, Submodule.mem_bot] at hx'
      rw [Submodule.mem_bot]
      rw [← map_zero ψ] at hx'
      exact ψ.injective hx'
  rw [hiff, isEssential_pi_mvPolynomial_iff]
  refine forall_congr' fun i ↦ ?_
  have hmap : (E.map ψ.toRingHom).map (MvPolynomial.map (Pi.evalRingHom Ri i)) =
      E.map (MvPolynomial.map ((Pi.evalRingHom Ri i).comp φ.toRingHom)) := by
    rw [Ideal.map_map]
    congr 1
    ext p m <;> simp [ψ]
  rw [hmap]

private lemma mem_jacobson_symm_single {ι R : Type*} [DecidableEq ι] [CommRing R]
    {Ri : ι → Type*} [∀ i, CommRing (Ri i)] (φ : R ≃+* ∀ i, Ri i) {i : ι} {b : Ri i}
    (hb : b ∈ Ring.jacobson (Ri i)) :
    φ.symm (Pi.single i b) ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hb ⊢
  intro m hm
  let πi : R →+* Ri i := (Pi.evalRingHom Ri i).comp φ.toRingHom
  have hπi_surj : Function.Surjective πi :=
    (Pi.evalRingHom Ri i).surjective.comp φ.surjective
  by_cases htop : m.map πi = ⊤
  · have h1 : (1 : Ri i) ∈ m.map πi := htop ▸ trivial
    obtain ⟨u, hu, hπu⟩ := (Ideal.mem_map_iff_of_surjective πi hπi_surj).mp h1
    have heq : φ.symm (Pi.single i b) = φ.symm (Pi.single i b) * u := by
      apply φ.injective
      ext j
      by_cases hji : j = i
      · subst hji
        have hπu' : φ u j = 1 := hπu
        simp [φ.apply_symm_apply, hπu']
      · simp [φ.apply_symm_apply, Pi.single_eq_of_ne hji]
    rw [heq]
    exact m.mul_mem_left _ hu
  · have hm'_max : (m.map πi).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 ↦ htop (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
        fun J x hle hxnot hxJ ↦ ?_⟩
      by_cases hctop : J.comap πi = ⊤
      · have h1 : (1 : R) ∈ J.comap πi := hctop ▸ trivial
        simpa [Ideal.mem_comap] using h1
      · have hcomap_eq : m = J.comap πi :=
          hm.eq_of_le hctop (fun y hym ↦ hle (Ideal.mem_map_of_mem πi hym))
        have hJ_eq : m.map πi = J := by
          rw [hcomap_eq]
          exact Ideal.map_comap_of_surjective πi hπi_surj J
        exact absurd (hJ_eq ▸ hxJ) hxnot
    have hbm' : b ∈ m.map πi := hb hm'_max
    obtain ⟨w, hw, hπw⟩ := (Ideal.mem_map_iff_of_surjective πi hπi_surj).mp hbm'
    have heq : φ.symm (Pi.single i b) = φ.symm (Pi.single i 1) * w := by
      apply φ.injective
      ext j
      by_cases hji : j = i
      · subst hji
        have hπw' : φ w j = b := hπw
        simp [φ.apply_symm_apply, hπw']
      · simp [φ.apply_symm_apply, Pi.single_eq_of_ne hji]
    rw [heq]
    exact m.mul_mem_left _ hw

/-- **Global Socle Generator**: if `φ : R ≃+* ∀ i, Ri i` decomposes `R`
as a finite product of Gorenstein Artinian local rings `Ri i` (`IsLocalRing.IsGorensteinArtin`),
then `TauCeti.socle R R` is a principal ideal `Ideal.span {s}` such that for each `i`,
`e i * s` (where `e i = φ.symm (Pi.single i 1)`) maps under `φ · i` to a generator of
`TauCeti.socle (Ri i) (Ri i)`. -/
theorem exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin {ι R : Type*} [Finite ι]
    [DecidableEq ι] [CommRing R] {Ri : ι → Type*} [∀ i, CommRing (Ri i)]
    [∀ i, IsLocalRing (Ri i)] [∀ i, IsArtinianRing (Ri i)]
    [∀ i, IsLocalRing.IsGorensteinArtin (Ri i)] (φ : R ≃+* ∀ i, Ri i) :
    ∃ s : R, Ideal.span ({s} : Set R) = TauCeti.socle R R ∧
      ∀ i : ι, Ideal.span ({φ (φ.symm (Pi.single i 1) * s) i} : Set (Ri i)) =
        TauCeti.socle (Ri i) (Ri i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hgen_i : ∀ i : ι, ∃ si : Ri i, Ideal.span ({si} : Set (Ri i)) =
      TauCeti.socle (Ri i) (Ri i) := fun i ↦ by
    have : IsSimpleModule (Ri i) (TauCeti.socle (Ri i) (Ri i)) :=
      (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_tauCetiSocle (Ri i)).mp inferInstance
    have hne : TauCeti.socle (Ri i) (Ri i) ≠ ⊥ := by
      rw [← IsLocalRing.socle_maximalIdeal_eq_socle (Ri i) (Ri i), ne_eq,
        Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing]
      exact not_subsingleton (Ri i)
    obtain ⟨si, hsi_mem, hsi0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨si, le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hsi_mem) ?_⟩
    have hspan_ne : (Submodule.span (Ri i) ({si} : Set (Ri i))).comap
        (TauCeti.socle (Ri i) (Ri i)).subtype ≠ ⊥ := by
      intro hbot
      have hmem : (⟨si, hsi_mem⟩ : TauCeti.socle (Ri i) (Ri i)) ∈
          (Submodule.span (Ri i) ({si} : Set (Ri i))).comap
            (TauCeti.socle (Ri i) (Ri i)).subtype :=
        Submodule.mem_span_singleton_self si
      rw [hbot, Submodule.mem_bot] at hmem
      exact hsi0 (congrArg Subtype.val hmem)
    have htop := (eq_bot_or_eq_top ((Submodule.span (Ri i) ({si} : Set (Ri i))).comap
      (TauCeti.socle (Ri i) (Ri i)).subtype)).resolve_left hspan_ne
    intro x hx
    have hmem : (⟨x, hx⟩ : TauCeti.socle (Ri i) (Ri i)) ∈
        (⊤ : Submodule (Ri i) (TauCeti.socle (Ri i) (Ri i))) := Submodule.mem_top
    rw [← htop, Submodule.mem_comap] at hmem
    exact hmem
  choose si hsi using hgen_i
  let s : R := φ.symm si
  have hφs : φ s = si := φ.apply_symm_apply si
  have hcomp_eq : ∀ i : ι, φ (φ.symm (Pi.single i 1) * s) i = si i := fun i ↦ by
    rw [map_mul, φ.apply_symm_apply, hφs, Pi.mul_apply, Pi.single_eq_same, one_mul]
  have : IsArtinianRing R := φ.symm.isArtinianRing
  refine ⟨s, ?_, fun i ↦ by rw [hcomp_eq i]; exact hsi i⟩
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, socle_eq_socle_jacobson_of_isArtinianRing]
    intro a ha
    apply φ.injective
    rw [smul_eq_mul, map_zero, map_mul, hφs]
    ext i
    rw [Pi.mul_apply, Pi.zero_apply]
    have hai : φ a i ∈ Ring.jacobson (Ri i) := by
      have hmax_i : ((Ideal.comap ((Pi.evalRingHom Ri i).comp φ.toRingHom)
          (IsLocalRing.maximalIdeal (Ri i)))).IsMaximal := by
        have hsurj : Function.Surjective ((Pi.evalRingHom Ri i).comp φ.toRingHom) :=
          (Pi.evalRingHom Ri i).surjective.comp φ.surjective
        exact Ideal.comap_isMaximal_of_surjective _ hsurj
      have hmem_max : φ a i ∈ IsLocalRing.maximalIdeal (Ri i) := by
        rw [Ring.jacobson_eq_sInf_isMaximal] at ha
        exact sInf_le (s := {I : Ideal R | I.IsMaximal}) hmax_i ha
      have hjac_eq : Ring.jacobson (Ri i) = IsLocalRing.maximalIdeal (Ri i) := by
        refine le_antisymm (Ring.jacobson_le_of_isMaximal _) fun x hx ↦ ?_
        rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
        intro m hm
        rwa [IsLocalRing.eq_maximalIdeal hm]
      rwa [hjac_eq]
    have hsi_jac : si i ∈ (Ring.jacobson (Ri i)).socle (Ri i) := by
      rw [← socle_eq_socle_jacobson_of_isArtinianRing, ← hsi i]
      exact Ideal.mem_span_singleton_self (si i)
    simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hsi_jac (φ a i) hai
  · intro x hx
    rw [socle_eq_socle_jacobson_of_isArtinianRing] at hx
    have hxi : ∀ i : ι, ∃ ci : Ri i, ci * si i = φ x i := fun i ↦ by
      have hx_jac_i : φ x i ∈ (Ring.jacobson (Ri i)).socle (Ri i) := by
        intro b hb
        rw [smul_eq_mul]
        have hb' : φ.symm (Pi.single i b) ∈ Ring.jacobson R := mem_jacobson_symm_single φ hb
        have h0 := hx _ hb'
        rw [smul_eq_mul] at h0
        have h0i := congrFun (congrArg φ h0) i
        simpa using h0i
      rw [← socle_eq_socle_jacobson_of_isArtinianRing, ← hsi i] at hx_jac_i
      obtain ⟨ci, hci⟩ := Ideal.mem_span_singleton.mp hx_jac_i
      exact ⟨ci, by simpa [mul_comm] using hci.symm⟩
    choose ci hci using hxi
    rw [Ideal.mem_span_singleton]
    refine ⟨φ.symm ci, ?_⟩
    apply φ.injective
    ext i
    rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply, Pi.mul_apply, mul_comm, hci i]

/-- **Gorenstein Artinian Global Criterion**: let
`φ : R ≃+* ∀ i, Ri i` decompose `R` as a finite product of Gorenstein Artinian local rings `Ri i`
with orthogonal idempotents `e i := φ.symm (Pi.single i 1)` and global socle generator `s`
(`Ideal.span {s} = TauCeti.socle R R`). An ideal `E` of `P = MvPolynomial Λ R` is essential in `P`
if and only if `E ⊓ Ideal.span {C (e i * s)} ≠ ⊥` for every `i`. -/
theorem isEssential_iff_forall_inf_span_C_idem_mul_ne_bot {ι R : Type*} [Finite ι]
    [DecidableEq ι] [CommRing R] {Ri : ι → Type*} [∀ i, CommRing (Ri i)]
    [∀ i, IsLocalRing (Ri i)] [∀ i, IsArtinianRing (Ri i)]
    [∀ i, IsLocalRing.IsGorensteinArtin (Ri i)] (φ : R ≃+* ∀ i, Ri i) {s : R}
    (hs : Ideal.span ({s} : Set R) = TauCeti.socle R R) (Λ : Type*)
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule _ _) ↔
      ∀ i : ι, E ⊓ Ideal.span {C (φ.symm (Pi.single i 1) * s)} ≠ ⊥ := by
  classical
  let _ := Fintype.ofFinite ι
  have : IsArtinianRing R := φ.symm.isArtinianRing
  rw [isEssential_iff_forall_map_proj_of_ringEquiv_pi φ Λ E]
  refine forall_congr' fun i ↦ ?_
  let si : Ri i := φ (φ.symm (Pi.single i 1) * s) i
  have hsi : Ideal.span ({si} : Set (Ri i)) = TauCeti.socle (Ri i) (Ri i) := by
    have hsi_mem : si ∈ TauCeti.socle (Ri i) (Ri i) := by
      rw [socle_eq_socle_jacobson_of_isArtinianRing]
      intro a ha
      rw [smul_eq_mul]
      have hs_mem : s ∈ (Ring.jacobson R).socle R := by
        rw [← socle_eq_socle_jacobson_of_isArtinianRing, ← hs]
        exact Ideal.mem_span_singleton_self s
      have ha' : φ.symm (Pi.single i a) ∈ Ring.jacobson R := mem_jacobson_symm_single φ ha
      have h0 : φ.symm (Pi.single i a) * (φ.symm (Pi.single i 1) * s) = 0 := by
        calc φ.symm (Pi.single i a) * (φ.symm (Pi.single i 1) * s) =
              (φ.symm (Pi.single i a) * φ.symm (Pi.single i 1)) * s := by ring
          _ = 0 := by
            have hprod_jac : φ.symm (Pi.single i a) * φ.symm (Pi.single i 1) ∈ Ring.jacobson R :=
              (Ring.jacobson R).mul_mem_right _ ha'
            simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hs_mem _ hprod_jac
      have h0i := congrFun (congrArg φ h0) i
      simpa [si] using h0i
    have hsi0 : si ≠ 0 := by
      intro hsi0'
      have hes0 : φ.symm (Pi.single i 1) * s = 0 := by
        apply φ.injective
        ext j
        by_cases hji : j = i
        · subst hji; simpa [si] using hsi0'
        · simp [map_mul, φ.apply_symm_apply, Pi.single_eq_of_ne hji]
      obtain ⟨s', hs'_eq, hs'_gen⟩ := exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin φ
      have hs_dvd : s' ∈ Ideal.span ({s} : Set R) := by
        rw [hs, ← hs'_eq]
        exact Ideal.mem_span_singleton_self s'
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs_dvd
      have hes'0 : φ.symm (Pi.single i 1) * (s * c) = 0 := by
        calc φ.symm (Pi.single i 1) * (s * c) =
              (φ.symm (Pi.single i 1) * s) * c := by ring
          _ = 0 := by rw [hes0, zero_mul]
      have hgen := hs'_gen i
      rw [hes'0, map_zero, Pi.zero_apply, Set.singleton_zero, Ideal.span_zero] at hgen
      have hbot : TauCeti.socle (Ri i) (Ri i) = ⊥ := hgen.symm
      rw [← IsLocalRing.socle_maximalIdeal_eq_socle (Ri i) (Ri i),
        Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing] at hbot
      exact not_subsingleton (Ri i) hbot
    have : IsSimpleModule (Ri i) (TauCeti.socle (Ri i) (Ri i)) :=
      (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_tauCetiSocle (Ri i)).mp inferInstance
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hsi_mem) ?_
    have hspan_ne : (Submodule.span (Ri i) ({si} : Set (Ri i))).comap
        (TauCeti.socle (Ri i) (Ri i)).subtype ≠ ⊥ := by
      intro hbot
      have hmem : (⟨si, hsi_mem⟩ : TauCeti.socle (Ri i) (Ri i)) ∈
          (Submodule.span (Ri i) ({si} : Set (Ri i))).comap
            (TauCeti.socle (Ri i) (Ri i)).subtype :=
        Submodule.mem_span_singleton_self si
      rw [hbot, Submodule.mem_bot] at hmem
      exact hsi0 (congrArg Subtype.val hmem)
    have htop := (eq_bot_or_eq_top ((Submodule.span (Ri i) ({si} : Set (Ri i))).comap
      (TauCeti.socle (Ri i) (Ri i)).subtype)).resolve_left hspan_ne
    intro x hx
    have hmem : (⟨x, hx⟩ : TauCeti.socle (Ri i) (Ri i)) ∈
        (⊤ : Submodule (Ri i) (TauCeti.socle (Ri i) (Ri i))) := Submodule.mem_top
    rw [← htop, Submodule.mem_comap] at hmem
    exact hmem
  rw [isEssential_iff_inf_span_C_ne_bot_of_isGorensteinArtin hsi]
  let πi : MvPolynomial Λ R →+* MvPolynomial Λ (Ri i) :=
    MvPolynomial.map ((Pi.evalRingHom Ri i).comp φ.toRingHom)
  have hπi_surj : Function.Surjective πi :=
    (MvPolynomial.map_surjective _ ((Pi.evalRingHom Ri i).surjective.comp φ.surjective))
  let Φ := mvPolynomialPiRingEquiv Λ Ri
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨y, hy_mem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hyE, hy_span⟩ := Submodule.mem_inf.mp hy_mem
    obtain ⟨g_i, hg_eq⟩ := Ideal.mem_span_singleton.mp hy_span
    obtain ⟨g, rfl⟩ := hπi_surj g_i
    rw [Ideal.mem_map_iff_of_surjective πi hπi_surj] at hyE
    obtain ⟨p, hpE, hpi⟩ := hyE
    let e_i : R := φ.symm (Pi.single i 1)
    let w : MvPolynomial Λ R := C e_i * p
    have hwE : w ∈ E := E.mul_mem_left _ hpE
    have hw_eq : w = C (e_i * s) * g := by
      apply (MvPolynomial.mapEquiv Λ φ).injective
      apply Φ.injective
      ext j m
      by_cases hji : j = i
      · subst hji
        have hcomp : ∀ z : MvPolynomial Λ R,
            Φ ((MvPolynomial.mapEquiv Λ φ) z) j =
              MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom) z := by
          intro z
          ext k
          simp [Φ, mvPolynomialPiRingEquiv, MvPolynomial.coeff_map]
        rw [hcomp w, hcomp (C (e_i * s) * g)]
        have hl : MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom) w =
            MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom) p := by
          simp [w, e_i, map_mul, map_C]
        have hr : MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom)
            (C (e_i * s) * g) = C si * πi g := by
          simp [e_i, si, πi, map_mul, map_C]
        rw [hl, hr, hpi, hg_eq, mul_comm]
      · have hcomp : ∀ z : MvPolynomial Λ R,
            Φ ((MvPolynomial.mapEquiv Λ φ) z) j =
              MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom) z := by
          intro z
          ext k
          simp [Φ, mvPolynomialPiRingEquiv, MvPolynomial.coeff_map]
        rw [hcomp w, hcomp (C (e_i * s) * g)]
        have hl : MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom) w = 0 := by
          simp [w, e_i, map_mul, map_C, Pi.single_eq_of_ne hji]
        have hr : MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom)
            (C (e_i * s) * g) = 0 := by
          simp [e_i, map_mul, map_C, Pi.single_eq_of_ne hji]
        rw [hl, hr]
    have hw_span : w ∈ Ideal.span ({C (e_i * s)} : Set (MvPolynomial Λ R)) :=
      Ideal.mem_span_singleton.mpr ⟨g, hw_eq⟩
    intro hbot
    have hw0 : w = 0 := by
      have hmem : w ∈ E ⊓ Ideal.span ({C (e_i * s)} : Set (MvPolynomial Λ R)) := ⟨hwE, hw_span⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    apply hy0
    have hpiw : πi w = 0 := by rw [hw0, map_zero]
    have hpiw' : πi w = πi p := by simp [πi, w, e_i, map_mul, map_C]
    rw [← hpi, ← hpiw', hpiw]
  · obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hwE, hw_span⟩ := Submodule.mem_inf.mp hw_mem
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hw_span
    let e_i : R := φ.symm (Pi.single i 1)
    have hπw_ne : πi (C (e_i * s) * g) ≠ 0 := by
      intro h0
      apply hw0
      apply (MvPolynomial.mapEquiv Λ φ).injective
      apply Φ.injective
      ext j m
      have hcomp : ∀ z : MvPolynomial Λ R,
          Φ ((MvPolynomial.mapEquiv Λ φ) z) j =
            MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom) z := by
        intro z
        ext k
        simp [Φ, mvPolynomialPiRingEquiv, MvPolynomial.coeff_map]
      rw [hcomp (C (e_i * s) * g), map_zero]
      by_cases hji : j = i
      · subst hji
        change (πi (C (e_i * s) * g)).coeff m = (0 : MvPolynomial Λ (Ri j)).coeff m
        rw [h0]
      · have hzero : MvPolynomial.map ((Pi.evalRingHom Ri j).comp φ.toRingHom)
            (C (e_i * s) * g) = 0 := by
          simp [e_i, map_mul, map_C, Pi.single_eq_of_ne hji]
        rw [hzero]
        simp [Φ, mvPolynomialPiRingEquiv]
    have hπw_mem : πi (C (e_i * s) * g) ∈
        E.map πi ⊓ Ideal.span ({C si} : Set (MvPolynomial Λ (Ri i))) := by
      refine ⟨Ideal.mem_map_of_mem πi hwE, Ideal.mem_span_singleton.mpr ⟨πi g, ?_⟩⟩
      simp [πi, e_i, si, map_mul, map_C]
    intro hbot
    rw [hbot, Submodule.mem_bot] at hπw_mem
    exact hπw_ne hπw_mem

private lemma zmod_prime_pow_isLocalRing {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    IsLocalRing (ZMod (p ^ k)) := by
  have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  have : NeZero (p ^ k) := ⟨by omega⟩
  have : Nontrivial (ZMod (p ^ k)) := ZMod.nontrivial_iff.mpr hgt.ne'
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ ?_
  rw [mem_nonunits_iff] at hx hy
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime] at hy
  rw [← ZMod.natCast_zmod_val (x + y), ZMod.isUnit_iff_coprime] at hxy
  have hpx : p ∣ x.val :=
    by_contra fun hnot ↦ hx ((hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right k)
  have hpy : p ∣ y.val :=
    by_contra fun hnot ↦ hy ((hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right k)
  have hpxy : p ∣ (x + y).val := by
    rw [ZMod.val_add]
    exact (Nat.dvd_mod_iff (dvd_pow_self p hk)).mpr (dvd_add hpx hpy)
  have hnot_cop : ¬ Nat.Coprime (x + y).val (p ^ k) := fun hc ↦
    hp.not_dvd_one ((Nat.dvd_gcd hpxy (dvd_pow_self p hk)).trans hc.gcd_eq_one.dvd)
  exact hnot_cop hxy

private lemma zmod_prime_pow_isGorensteinArtin {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    let _ := zmod_prime_pow_isLocalRing hp hk
    IsLocalRing.IsGorensteinArtin (ZMod (p ^ k)) := by
  let _ := zmod_prime_pow_isLocalRing hp hk
  let q := p ^ k
  have hq_pos : 0 < q := pow_pos hp.pos k
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle]
  let ψ : ZMod q →+* ZMod p := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have hψ_surj : Function.Surjective ψ := fun y ↦ ⟨(y.val : ZMod q), by
    have hcomp : ψ.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom (ZMod p) :=
      Subsingleton.elim _ _
    have h1 := RingHom.congr_fun hcomp y.val
    simp⟩
  have hker : RingHom.ker ψ = Ideal.span ({(p : ZMod q)} : Set (ZMod q)) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hcast : ((x.val : ℕ) : ZMod p) = 0 := by
        have hcomp : ψ.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom (ZMod p) :=
          Subsingleton.elim _ _
        have h1 : ψ ((x.val : ℕ) : ZMod q) = ((x.val : ℕ) : ZMod p) :=
          RingHom.congr_fun hcomp x.val
        rw [← h1, ZMod.natCast_zmod_val, hx]
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
      refine ⟨(m : ZMod q), ?_⟩
      calc x = (x.val : ZMod q) := (ZMod.natCast_zmod_val x).symm
        _ = ((p * m : ℕ) : ZMod q) := by rw [hm]
        _ = (p : ZMod q) * (m : ZMod q) := Nat.cast_mul p m
    · rintro ⟨y, rfl⟩
      rw [map_mul]
      have hp0 : ψ (p : ZMod q) = 0 := by
        have hcomp : ψ.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom (ZMod p) :=
          Subsingleton.elim _ _
        have h1 := RingHom.congr_fun hcomp p
        simp
      rw [hp0, zero_mul]
  have hp_max : (Ideal.span ({(p : ZMod q)} : Set (ZMod q))).IsMaximal := by
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective ψ hψ_surj
  have hmax_eq : IsLocalRing.maximalIdeal (ZMod q) =
      Ideal.span ({(p : ZMod q)} : Set (ZMod q)) :=
    (IsLocalRing.eq_maximalIdeal hp_max).symm
  let s₀ : ZMod q := ((p ^ (k - 1) : ℕ) : ZMod q)
  have hs₀_mem : s₀ ∈ (IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q) := by
    rw [hmax_eq, Ideal.mem_socle_iff]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [smul_eq_mul]
    calc ((p : ZMod q) * b) * s₀ =
          b * (((p * p ^ (k - 1) : ℕ) : ZMod q)) := by
            simp only [s₀, Nat.cast_mul]; ring
      _ = b * ((q : ℕ) : ZMod q) := by
            have hq_eq : p * p ^ (k - 1) = q := by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
            rw [hq_eq]
      _ = 0 := by simp
  have hs₀_ne : s₀ ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hlt : p ^ (k - 1) < q :=
      Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one)
    exact Nat.not_lt.mpr (Nat.le_of_dvd (pow_pos hp.pos _) hdvd) hlt
  have hgen : ∀ x ∈ (IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q),
      ∃ c : ZMod q, c • s₀ = x := by
    intro x hx
    have hpx : (p : ZMod q) * x = 0 := by
      have hp_mem : (p : ZMod q) ∈ IsLocalRing.maximalIdeal (ZMod q) := by
        rw [hmax_eq]
        exact Ideal.mem_span_singleton_self _
      simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hx (p : ZMod q) hp_mem
    have hcast0 : ((p * x.val : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hpx]
    have hdvd : q ∣ p * x.val := (ZMod.natCast_eq_zero_iff (p * x.val) q).mp hcast0
    have hq_eq : q = p * p ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    have hdvd' : p * p ^ (k - 1) ∣ p * x.val := hq_eq ▸ hdvd
    obtain ⟨c, hc⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
    refine ⟨(c : ZMod q), ?_⟩
    rw [smul_eq_mul]
    calc (c : ZMod q) * s₀ = ((p ^ (k - 1) * c : ℕ) : ZMod q) := by
          simp only [s₀, Nat.cast_mul, mul_comm]
      _ = (x.val : ZMod q) := by rw [hc]
      _ = x := ZMod.natCast_zmod_val x
  have hne_bot : (IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hs₀_mem
    exact hs₀_ne hs₀_mem
  have : Nontrivial ((IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q)) :=
    Submodule.nontrivial_iff_ne_bot.mpr hne_bot
  rw [isSimpleModule_iff, isSimpleOrder_iff]
  refine ⟨inferInstance, fun N ↦ or_iff_not_imp_left.mpr fun hNbot ↦ ?_⟩
  obtain ⟨⟨x, hx_soc⟩, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
  have hx_val0 : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  obtain ⟨c, rfl⟩ := hgen x hx_soc
  have hc_not_max : c ∉ IsLocalRing.maximalIdeal (ZMod q) := by
    intro hc_max
    rw [hmax_eq] at hc_max
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hc_max
    apply hx_val0
    calc ((p : ZMod q) * d) • s₀ = d • ((p : ZMod q) • s₀) := by
          rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      _ = 0 := by
          have hp_mem : (p : ZMod q) ∈ IsLocalRing.maximalIdeal (ZMod q) := by
            rw [hmax_eq]; exact Ideal.mem_span_singleton_self _
          rw [Ideal.mem_socle_iff.mp hs₀_mem (p : ZMod q) hp_mem, smul_zero]
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hc_not_max
  have hs₀N : (⟨s₀, hs₀_mem⟩ : (IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q)) ∈ N := by
    have heq : (↑u⁻¹ : ZMod q) • (⟨c • s₀, hx_soc⟩ :
        (IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q)) = ⟨s₀, hs₀_mem⟩ := by
      ext
      simp [← hu]
    rw [← heq]
    exact N.smul_mem _ hxN
  rw [eq_top_iff]
  rintro ⟨y, hy_soc⟩ _
  obtain ⟨d, rfl⟩ := hgen y hy_soc
  have heq : d • (⟨s₀, hs₀_mem⟩ : (IsLocalRing.maximalIdeal (ZMod q)).socle (ZMod q)) =
      ⟨d • s₀, hy_soc⟩ := rfl
  rw [← heq]
  exact N.smul_mem d hs₀N

private lemma zmod_idem_mul_socle_eq_span_div_prime {n : ℕ} (hn0 : n ≠ 0) {s : ZMod n}
    (hs : Ideal.span ({s} : Set (ZMod n)) = TauCeti.socle (ZMod n) (ZMod n))
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    let _ : NeZero n := ⟨hn0⟩
    let φ : ZMod n ≃+* ∀ q : n.primeFactors, ZMod (q.1 ^ n.factorization q.1) :=
      ZMod.equivPi n hn0
    Ideal.span ({φ.symm (Pi.single ⟨p, hp⟩ 1) * s} : Set (ZMod n)) =
      Ideal.span ({((n / p : ℕ) : ZMod n)} : Set (ZMod n)) := by
  have : NeZero n := ⟨hn0⟩
  let φ : ZMod n ≃+* ∀ q : n.primeFactors, ZMod (q.1 ^ n.factorization q.1) :=
    ZMod.equivPi n hn0
  have hne_all : ∀ q : n.primeFactors, NeZero (q.1 ^ n.factorization q.1) := fun q ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
  have hlocal_all : ∀ q : n.primeFactors, IsLocalRing (ZMod (q.1 ^ n.factorization q.1)) :=
    fun q ↦ zmod_prime_pow_isLocalRing (Nat.prime_of_mem_primeFactors q.2)
      (Finsupp.mem_support_iff.mp q.2)
  have hart_all : ∀ q : n.primeFactors, IsArtinianRing (ZMod (q.1 ^ n.factorization q.1)) :=
    fun q ↦ by
      have := hne_all q
      exact IsArtinianRing.of_finite (ZMod (q.1 ^ n.factorization q.1))
        (ZMod (q.1 ^ n.factorization q.1))
  have hgor_all : ∀ q : n.primeFactors,
      IsLocalRing.IsGorensteinArtin (ZMod (q.1 ^ n.factorization q.1)) := fun q ↦
    zmod_prime_pow_isGorensteinArtin (Nat.prime_of_mem_primeFactors q.2)
      (Finsupp.mem_support_iff.mp q.2)
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hk_pos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  let q := p ^ n.factorization p
  have hq_pos : 0 < q := pow_pos hp_prime.pos _
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : IsLocalRing (ZMod q) := hlocal_all ⟨p, hp⟩
  have : IsArtinianRing (ZMod q) := hart_all ⟨p, hp⟩
  have : IsLocalRing.IsGorensteinArtin (ZMod q) := hgor_all ⟨p, hp⟩
  have hgen_p : Ideal.span ({φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩} : Set (ZMod q)) =
      TauCeti.socle (ZMod q) (ZMod q) := by
    obtain ⟨s', hs', hs'_gen⟩ := exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin φ
    have hss' : Ideal.span ({s} : Set (ZMod n)) = Ideal.span ({s'} : Set (ZMod n)) :=
      hs.trans hs'.symm
    have hmap_eq : Ideal.span ({φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩} : Set (ZMod q)) =
        Ideal.span ({φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s') ⟨p, hp⟩} : Set (ZMod q)) := by
      have h1 : s ∈ Ideal.span ({s'} : Set (ZMod n)) := by
        rw [← hss']; exact Ideal.mem_span_singleton_self s
      have h2 : s' ∈ Ideal.span ({s} : Set (ZMod n)) := by
        rw [hss']; exact Ideal.mem_span_singleton_self s'
      obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton.mp h1
      obtain ⟨c2, hc2⟩ := Ideal.mem_span_singleton.mp h2
      apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      · refine ⟨φ c1 ⟨p, hp⟩, ?_⟩
        calc φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩ =
              φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * (s' * c1)) ⟨p, hp⟩ := by rw [hc1]
          _ = φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s') ⟨p, hp⟩ * φ c1 ⟨p, hp⟩ := by
            rw [← mul_assoc, map_mul, Pi.mul_apply]
      · refine ⟨φ c2 ⟨p, hp⟩, ?_⟩
        calc φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s') ⟨p, hp⟩ =
              φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * (s * c2)) ⟨p, hp⟩ := by rw [hc2]
          _ = φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩ * φ c2 ⟨p, hp⟩ := by
            rw [← mul_assoc, map_mul, Pi.mul_apply]
    rw [hmap_eq]
    exact hs'_gen ⟨p, hp⟩
  have hnp_gen : Ideal.span ({φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩} : Set (ZMod q)) =
      TauCeti.socle (ZMod q) (ZMod q) := by
    have hq_dvd : q ∣ n := Nat.ordProj_dvd n p
    have hnp_coprime : Nat.Coprime (n / q) p := (Nat.coprime_ordCompl hp_prime hn0).symm
    have hnp_eq : n / p = (n / q) * p ^ (n.factorization p - 1) := by
      have h1 : n = (n / q) * q := (Nat.div_mul_cancel hq_dvd).symm
      have h2 : q = p * p ^ (n.factorization p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk_pos]
      calc n / p = ((n / q) * (p * p ^ (n.factorization p - 1))) / p := by
            rw [← h2, ← h1]
        _ = (n / q) * p ^ (n.factorization p - 1) := by
            rw [mul_left_comm, Nat.mul_div_cancel_left _ hp_prime.pos]
    have hφ_np : φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩ = ((n / p : ℕ) : ZMod q) := by
      have hcomp : ((Pi.evalRingHom _ ⟨p, hp⟩).comp φ.toRingHom).comp (Nat.castRingHom (ZMod n)) =
          Nat.castRingHom (ZMod q) := Subsingleton.elim _ _
      exact RingHom.congr_fun hcomp (n / p)
    rw [hφ_np, hnp_eq, Nat.cast_mul]
    have hunit : IsUnit ((n / q : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime (n / q) q).mpr (hnp_coprime.pow_right _)
    rw [Ideal.span_singleton_mul_left_unit hunit _]
    have hpk_mem : ((p ^ (n.factorization p - 1) : ℕ) : ZMod q) ∈
        TauCeti.socle (ZMod q) (ZMod q) := by
      rw [socle_eq_socle_jacobson_of_isArtinianRing]
      intro a ha
      rw [smul_eq_mul]
      let ψ : ZMod q →+* ZMod p := ZMod.castHom (dvd_pow_self p hk_pos.ne') (ZMod p)
      have hψ_surj : Function.Surjective ψ := fun y ↦ ⟨(y.val : ZMod q), by
        have hcomp : ψ.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom (ZMod p) :=
          Subsingleton.elim _ _
        have h1 := RingHom.congr_fun hcomp y.val
        simp⟩
      have hp_max : (Ideal.span ({(p : ZMod q)} : Set (ZMod q))).IsMaximal := by
        have hker : RingHom.ker ψ = Ideal.span ({(p : ZMod q)} : Set (ZMod q)) := by
          ext x
          rw [RingHom.mem_ker, Ideal.mem_span_singleton]
          refine ⟨fun hx ↦ ?_, ?_⟩
          · have hcast : ((x.val : ℕ) : ZMod p) = 0 := by
              have hcomp : ψ.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom (ZMod p) :=
                Subsingleton.elim _ _
              have h1 : ψ ((x.val : ℕ) : ZMod q) = ((x.val : ℕ) : ZMod p) :=
                RingHom.congr_fun hcomp x.val
              rw [← h1, ZMod.natCast_zmod_val, hx]
            obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
            refine ⟨(m : ZMod q), ?_⟩
            calc x = (x.val : ZMod q) := (ZMod.natCast_zmod_val x).symm
              _ = ((p * m : ℕ) : ZMod q) := by rw [hm]
              _ = (p : ZMod q) * (m : ZMod q) := Nat.cast_mul p m
          · rintro ⟨y, rfl⟩
            rw [map_mul]
            have hp0 : ψ (p : ZMod q) = 0 := by
              have hcomp : ψ.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom (ZMod p) :=
                Subsingleton.elim _ _
              have h1 := RingHom.congr_fun hcomp p
              simp
            rw [hp0, zero_mul]
        rw [← hker]
        exact RingHom.ker_isMaximal_of_surjective ψ hψ_surj
      have ha_mem : a ∈ Ideal.span ({(p : ZMod q)} : Set (ZMod q)) := by
        rw [Ring.jacobson_eq_sInf_isMaximal] at ha
        exact sInf_le (s := {I : Ideal (ZMod q) | I.IsMaximal}) hp_max ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha_mem
      calc ((p : ZMod q) * b) * ((p ^ (n.factorization p - 1) : ℕ) : ZMod q) =
            b * (((p * p ^ (n.factorization p - 1) : ℕ) : ZMod q)) := by
              rw [Nat.cast_mul]; ring
        _ = b * ((q : ℕ) : ZMod q) := by
              have hq_eq : p * p ^ (n.factorization p - 1) = q := by
                rw [← pow_succ', Nat.sub_add_cancel hk_pos]
              rw [hq_eq]
        _ = 0 := by simp
    have hpk_ne : ((p ^ (n.factorization p - 1) : ℕ) : ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hlt : p ^ (n.factorization p - 1) < q :=
        Nat.pow_lt_pow_right hp_prime.one_lt (Nat.sub_lt hk_pos zero_lt_one)
      exact Nat.not_lt.mpr (Nat.le_of_dvd (pow_pos hp_prime.pos _) hdvd) hlt
    have : IsSimpleModule (ZMod q) (TauCeti.socle (ZMod q) (ZMod q)) :=
      (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_tauCetiSocle (ZMod q)).mp inferInstance
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hpk_mem) ?_
    have hspan_ne : (Submodule.span (ZMod q)
        ({((p ^ (n.factorization p - 1) : ℕ) : ZMod q)} : Set (ZMod q))).comap
        (TauCeti.socle (ZMod q) (ZMod q)).subtype ≠ ⊥ := by
      intro hbot
      have hmem : (⟨((p ^ (n.factorization p - 1) : ℕ) : ZMod q), hpk_mem⟩ :
          TauCeti.socle (ZMod q) (ZMod q)) ∈
          (Submodule.span (ZMod q)
            ({((p ^ (n.factorization p - 1) : ℕ) : ZMod q)} : Set (ZMod q))).comap
            (TauCeti.socle (ZMod q) (ZMod q)).subtype :=
        Submodule.mem_span_singleton_self _
      rw [hbot, Submodule.mem_bot] at hmem
      exact hpk_ne (congrArg Subtype.val hmem)
    have htop := (eq_bot_or_eq_top ((Submodule.span (ZMod q)
      ({((p ^ (n.factorization p - 1) : ℕ) : ZMod q)} : Set (ZMod q))).comap
      (TauCeti.socle (ZMod q) (ZMod q)).subtype)).resolve_left hspan_ne
    intro x hx
    have hmem : (⟨x, hx⟩ : TauCeti.socle (ZMod q) (ZMod q)) ∈
        (⊤ : Submodule (ZMod q) (TauCeti.socle (ZMod q) (ZMod q))) := Submodule.mem_top
    rw [← htop, Submodule.mem_comap] at hmem
    exact hmem
  have hcomp_span : Ideal.span ({φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩} : Set (ZMod q)) =
      Ideal.span ({φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩} : Set (ZMod q)) :=
    hgen_p.trans hnp_gen.symm
  have h1 : φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩ ∈
      Ideal.span ({φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩} : Set (ZMod q)) := by
    rw [← hcomp_span]; exact Ideal.mem_span_singleton_self _
  have h2 : φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩ ∈
      Ideal.span ({φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩} : Set (ZMod q)) := by
    rw [hcomp_span]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨c2, hc2⟩ := Ideal.mem_span_singleton.mp h2
  have hnp_other : ∀ r : n.primeFactors, r ≠ ⟨p, hp⟩ → φ ((n / p : ℕ) : ZMod n) r = 0 := by
    intro r hr
    have hrp : r.1 ≠ p := fun h ↦ hr (Subtype.ext h)
    have hr_prime : Nat.Prime r.1 := Nat.prime_of_mem_primeFactors r.2
    have hcop : Nat.Coprime (r.1 ^ n.factorization r.1) p :=
      (hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
        hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hdvd)).pow_left _
    have hdvd_n : r.1 ^ n.factorization r.1 ∣ n := Nat.ordProj_dvd n r.1
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hdvd_np : r.1 ^ n.factorization r.1 ∣ n / p := by
      have hmul : r.1 ^ n.factorization r.1 ∣ p * (n / p) := by
        rwa [Nat.mul_div_cancel' hp_dvd]
      exact hcop.dvd_of_dvd_mul_left hmul
    have hφ_r : φ ((n / p : ℕ) : ZMod n) r = ((n / p : ℕ) : ZMod (r.1 ^ n.factorization r.1)) := by
      have hcomp : ((Pi.evalRingHom _ r).comp φ.toRingHom).comp (Nat.castRingHom (ZMod n)) =
          Nat.castRingHom (ZMod (r.1 ^ n.factorization r.1)) := Subsingleton.elim _ _
      exact RingHom.congr_fun hcomp (n / p)
    rw [hφ_r]
    exact (ZMod.natCast_eq_zero_iff (n / p) (r.1 ^ n.factorization r.1)).mpr hdvd_np
  apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  · refine ⟨(ZMod.equivPi n hn0).symm (Pi.single ⟨p, hp⟩ c1), ?_⟩
    apply (ZMod.equivPi n hn0).injective
    ext r
    by_cases hr : r = ⟨p, hp⟩
    · subst hr
      have hstep1 : (ZMod.equivPi n hn0) ((ZMod.equivPi n hn0).symm (Pi.single ⟨p, hp⟩ 1) * s)
          ⟨p, hp⟩ = φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩ := rfl
      have hstep2 : (ZMod.equivPi n hn0)
          (((n / p : ℕ) : ZMod n) * (ZMod.equivPi n hn0).symm (Pi.single ⟨p, hp⟩ c1)) ⟨p, hp⟩ =
          φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩ * c1 := by
        rw [map_mul, (ZMod.equivPi n hn0).apply_symm_apply, Pi.mul_apply, Pi.single_eq_same]
      rw [hstep1, hc1, hstep2]
    · rw [map_mul, (ZMod.equivPi n hn0).apply_symm_apply, Pi.mul_apply, Pi.single_eq_of_ne hr,
        zero_mul, map_mul, (ZMod.equivPi n hn0).apply_symm_apply, Pi.mul_apply,
        Pi.single_eq_of_ne hr, mul_zero]
  · refine ⟨(ZMod.equivPi n hn0).symm (Pi.single ⟨p, hp⟩ c2), ?_⟩
    apply (ZMod.equivPi n hn0).injective
    ext r
    by_cases hr : r = ⟨p, hp⟩
    · subst hr
      have hstep1 : (ZMod.equivPi n hn0) ((n / p : ℕ) : ZMod n) ⟨p, hp⟩ =
          φ ((n / p : ℕ) : ZMod n) ⟨p, hp⟩ := rfl
      have hstep2 : (ZMod.equivPi n hn0)
          ((ZMod.equivPi n hn0).symm (Pi.single ⟨p, hp⟩ 1) * s *
            (ZMod.equivPi n hn0).symm (Pi.single ⟨p, hp⟩ c2)) ⟨p, hp⟩ =
          φ (φ.symm (Pi.single ⟨p, hp⟩ 1) * s) ⟨p, hp⟩ * c2 := by
        rw [map_mul, (ZMod.equivPi n hn0).apply_symm_apply, Pi.mul_apply, Pi.single_eq_same]
      rw [hstep1, hc2, hstep2]
    · have hother : (ZMod.equivPi n hn0) ((n / p : ℕ) : ZMod n) r = 0 := hnp_other r hr
      rw [hother, map_mul, (ZMod.equivPi n hn0).apply_symm_apply, Pi.mul_apply,
        Pi.single_eq_of_ne hr, mul_zero]

/-- **Modular Coefficients Criterion**: for any integer `n > 1`
and any ideal `E` of `P = MvPolynomial Λ (ZMod n)`, `E` is essential in `P` if and only if
`E ⊓ Ideal.span {C ((n / p : ℕ) : ZMod n)} ≠ ⊥` for every prime `p ∈ n.primeFactors`. -/
theorem isEssential_zmod_iff {n : ℕ} (hn : 1 < n) (Λ : Type*)
    (E : Ideal (MvPolynomial Λ (ZMod n))) :
    TauCeti.IsEssential (E : Submodule _ _) ↔
      ∀ p ∈ n.primeFactors,
        E ⊓ Ideal.span {C ((n / p : ℕ) : ZMod n)} ≠ ⊥ := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let φ : ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1) :=
    ZMod.equivPi n hn0
  have : ∀ p : n.primeFactors, NeZero (p.1 ^ n.factorization p.1) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have : ∀ p : n.primeFactors, IsLocalRing (ZMod (p.1 ^ n.factorization p.1)) := fun p ↦
    zmod_prime_pow_isLocalRing (Nat.prime_of_mem_primeFactors p.2) (Finsupp.mem_support_iff.mp p.2)
  have : ∀ p : n.primeFactors, IsArtinianRing (ZMod (p.1 ^ n.factorization p.1)) := fun p ↦
    IsArtinianRing.of_finite (ZMod (p.1 ^ n.factorization p.1))
      (ZMod (p.1 ^ n.factorization p.1))
  have : ∀ p : n.primeFactors,
      IsLocalRing.IsGorensteinArtin (ZMod (p.1 ^ n.factorization p.1)) := fun p ↦
    zmod_prime_pow_isGorensteinArtin (Nat.prime_of_mem_primeFactors p.2)
      (Finsupp.mem_support_iff.mp p.2)
  obtain ⟨s, hs, _⟩ := exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin φ
  rw [isEssential_iff_forall_inf_span_C_idem_mul_ne_bot φ hs Λ E]
  have hspan_eq : ∀ p (hp : p ∈ n.primeFactors),
      Ideal.span ({C (φ.symm (Pi.single ⟨p, hp⟩ 1) * s)} : Set (MvPolynomial Λ (ZMod n))) =
        Ideal.span ({C ((n / p : ℕ) : ZMod n)} : Set (MvPolynomial Λ (ZMod n))) := by
    intro p hp
    have hideal := zmod_idem_mul_socle_eq_span_div_prime hn0 hs hp
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · have hmem : φ.symm (Pi.single ⟨p, hp⟩ 1) * s ∈
          Ideal.span ({((n / p : ℕ) : ZMod n)} : Set (ZMod n)) := by
        rw [← hideal]; exact Ideal.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨C c, by rw [← map_mul, hc]⟩
    · have hmem : ((n / p : ℕ) : ZMod n) ∈
          Ideal.span ({φ.symm (Pi.single ⟨p, hp⟩ 1) * s} : Set (ZMod n)) := by
        rw [hideal]; exact Ideal.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨C c, by rw [← map_mul, hc]⟩
  refine ⟨fun h p hp ↦ ?_, fun h p ↦ ?_⟩
  · rw [← hspan_eq p hp]
    exact h ⟨p, hp⟩
  · rw [hspan_eq p.1 p.2]
    exact h p.1 p.2

end FiniteProductsAndZMod

end Papers.arxiv_2608_14411
