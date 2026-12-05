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

public import PaperLib.Algebra.MvPolynomial.Content
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.SerreCondition.Basic

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Prime
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# McCoy Tests, Associated Primes, and Serre's Condition $(S_1)$ for Essential Ideals

Formalizes Section 2 of Goswami and Mesiti, *Detecting Essential Ideals in Polynomial Rings*
(`arXiv:2608.14411`):
- McCoy's zero-divisor criterion for detecting essential ideals in multivariate polynomial rings
  `MvPolynomial Λ R` over an arbitrary nonzero commutative ring `R`;
- reduction of the test class to polynomials whose content annihilator lies in
  `associatedPrimes R R` when `R` is Noetherian, using the
  constructive maximal-annihilator multiplier argument;
- domain specialization, test-class inclusion, finiteness of `associatedPrimes R R`, and prime
  containment of test polynomial contents;
- further reduction to minimal primes `minimalPrimes R` under Serre's condition `(S_1)`
  (`Module.SatisfiesSerreS 1 R R`), with specializations to Noetherian
  Cohen--Macaulay and Noetherian reduced coefficient rings.

## Main declarations

* `Papers.arxiv_2608_14411.isEssential_iff_forall_annihilator_contentIdeal_ne_bot`:
  general commutative McCoy essentiality criterion.
* `Papers.arxiv_2608_14411.exists_smul_ne_zero_annihilator_contentIdeal_mem_associatedPrimes`,
  `Papers.arxiv_2608_14411.isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes`:
  Noetherian associated-prime essentiality criterion.
* `Papers.arxiv_2608_14411.isEssential_mvPolynomial_iff_ne_bot_of_isDomain`,
  `Papers.arxiv_2608_14411.noetherian_testClass_subset_general_testClass`,
  `Papers.arxiv_2608_14411.finite_associatedPrimes`: domain and test-class comparisons.
* `Papers.arxiv_2608_14411.exists_mem_associatedPrimes_contentIdeal_le`:
  prime containment of content ideals of Noetherian test polynomials.
* `Papers.arxiv_2608_14411.isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes`,
  `Papers.arxiv_2608_14411.isEssential_of_cm`,
  `Papers.arxiv_2608_14411.isEssential_of_isReduced`,
  `Papers.arxiv_2608_14411.exists_mem_minimalPrimes_contentIdeal_le`:
  minimal-prime essentiality criteria under Serre's condition `(S_1)`.

## Source correspondence

* `arxiv_version.tex`:
  * `\label{theorgencomm}`: `isEssential_iff_forall_annihilator_contentIdeal_ne_bot`.
  * `\label{theornoetherian}`:
    `exists_smul_ne_zero_annihilator_contentIdeal_mem_associatedPrimes`,
    `isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes`.
  * `\label{remarkcomparenoethclassgencomm}`: `isEssential_mvPolynomial_iff_ne_bot_of_isDomain`,
    `noetherian_testClass_subset_general_testClass`, `finite_associatedPrimes`.
  * `\label{propcfcontained}`: `exists_mem_associatedPrimes_contentIdeal_le`.
  * `\label{theorconditionS1}`:
    `isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes`,
    `isEssential_of_cm`,
    `isEssential_of_isReduced`,
    `exists_mem_minimalPrimes_contentIdeal_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace Papers.arxiv_2608_14411

section CommRingEssential

variable {A : Type*} [CommRing A]

/-- In a nonzero commutative ring `A`, an ideal `E` is essential if and only if `E ≠ ⊥` and `E`
meets every nonzero principal ideal nontrivially. -/
theorem isEssential_ideal_iff_forall_ne_bot_span_singleton [Nontrivial A] (E : Ideal A) :
    TauCeti.IsEssential (E : Submodule A A) ↔
      E ≠ ⊥ ∧ ∀ f : A, f ≠ 0 → E ⊓ Ideal.span {f} ≠ ⊥ := by
  refine ⟨fun hE ↦ ⟨hE.ne_bot, fun f hf hbot ↦ ?_⟩, fun ⟨hE0, hprin⟩ ↦ ?_⟩
  · have hspan : Ideal.span ({f} : Set A) = ⊥ := TauCeti.isEssential_iff.mp hE _ hbot
    exact hf (Ideal.span_singleton_eq_bot.mp hspan)
  · rw [TauCeti.isEssential_iff]
    intro J hEJ
    by_contra hJ0
    obtain ⟨f, hfJ, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    apply hprin f hf0
    rw [eq_bot_iff]
    exact le_trans (inf_le_inf_left E ((Ideal.span_singleton_le_iff_mem J).mpr hfJ)) hEJ.le

/-- In an integral domain `A`, an ideal `E` is essential if and only if `E ≠ ⊥`. -/
theorem isEssential_iff_ne_bot_of_isDomain [IsDomain A] (E : Ideal A) :
    TauCeti.IsEssential (E : Submodule A A) ↔ E ≠ ⊥ := by
  refine ⟨fun hE ↦ hE.ne_bot, fun hE0 ↦ ?_⟩
  rw [isEssential_ideal_iff_forall_ne_bot_span_singleton]
  refine ⟨hE0, fun f hf0 hbot ↦ ?_⟩
  obtain ⟨e, heE, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE0
  have hef : e * f ∈ E ⊓ Ideal.span ({f} : Set A) :=
    ⟨E.mul_mem_right f heE, Ideal.mem_span_singleton.mpr ⟨e, mul_comm e f⟩⟩
  rw [hbot, Submodule.mem_bot] at hef
  exact mul_ne_zero he0 hf0 hef

end CommRingEssential

section GeneralCommutative

variable {R Λ : Type*} [CommRing R]

/-- **McCoy Essentiality Criterion**: let `R` be a nonzero commutative
ring and `E` an ideal of `P = MvPolynomial Λ R`. Then `E` is essential in `P` if and only if
`E ≠ ⊥` and `E ⊓ Ideal.span {f} ≠ ⊥` for every nonzero `f : MvPolynomial Λ R` whose content ideal
has nontrivial annihilator in `R`. -/
theorem isEssential_iff_forall_annihilator_contentIdeal_ne_bot [Nontrivial R]
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal.annihilator ≠ ⊥ → E ⊓ Ideal.span {f} ≠ ⊥ := by
  rw [isEssential_ideal_iff_forall_ne_bot_span_singleton]
  refine ⟨fun ⟨hE0, hprin⟩ ↦ ⟨hE0, fun f hf0 _ ↦ hprin f hf0⟩,
    fun ⟨hE0, htest⟩ ↦ ⟨hE0, fun f hf0 ↦ ?_⟩⟩
  by_cases hann : f.contentIdeal.annihilator = ⊥
  · have hreg : f ∈ (MvPolynomial Λ R)⁰ :=
      MvPolynomial.mem_nonZeroDivisors_iff_annihilator_contentIdeal_eq_bot.mpr hann
    obtain ⟨e, heE, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE0
    intro hbot
    have hef : e * f ∈ E ⊓ Ideal.span ({f} : Set (MvPolynomial Λ R)) :=
      ⟨E.mul_mem_right f heE, Ideal.mem_span_singleton.mpr ⟨e, mul_comm e f⟩⟩
    rw [hbot, Submodule.mem_bot] at hef
    exact he0 (mem_nonZeroDivisors_iff_right.mp hreg e hef)
  · exact htest f hf0 hann

end GeneralCommutative

section NoetherianCoefficients

variable {R Λ : Type*} [CommRing R]

private lemma isDomain_of_isPrime_bot [Nontrivial R] (hp : (⊥ : Ideal R).IsPrime) :
    IsDomain R :=
  let h : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    have hmem : a * b ∈ (⊥ : Ideal R) := by simp [hab]
    simpa using hp.mem_or_mem hmem⟩
  @NoZeroDivisors.to_isDomain R _ _ h

private lemma annihilator_contentIdeal_eq_iInf_coeffs (p : MvPolynomial Λ R) :
    p.contentIdeal.annihilator =
      ⨅ c ∈ p.coeffs, (Ideal.span ({c} : Set R)).annihilator := by
  ext a
  simp only [Submodule.mem_annihilator, MvPolynomial.contentIdeal_def, Submodule.mem_iInf]
  refine ⟨fun h c hc n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hn
    rw [smul_eq_mul]
    have hmul : a * (c * r) = (a * c) * r := by ring
    have hac : a * c = 0 := by
      simpa [smul_eq_mul] using h c (Ideal.subset_span (Finset.mem_coe.mpr hc))
    rw [hmul, hac, zero_mul]
  · refine Submodule.span_induction (fun c hc ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
      (fun r u _ hu ↦ ?_) hn
    · exact h c (Finset.mem_coe.mp hc) c (Ideal.mem_span_singleton_self c)
    · rw [smul_eq_mul] at hu ⊢
      calc a * (r * u) = r * (a * u) := by ring
        _ = 0 := by rw [hu, mul_zero]

private lemma exists_mem_associatedPrimes_of_eq_iInf_finset {p : Ideal R} (hp : p.IsPrime)
    (hp_ne : p ≠ ⊤) {s : Finset R}
    (heq : p = ⨅ c ∈ s, (Ideal.span ({c} : Set R)).annihilator) :
    p ∈ associatedPrimes R R := by
  classical
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    exact hp_ne (by simpa using heq)
  have hex : ∃ c ∈ s, (Ideal.span ({c} : Set R)).annihilator ≤ p := by
    by_contra! hall
    have hall' : ∀ c : {c // c ∈ s}, ∃ r : R,
        r ∈ (Ideal.span ({c.1} : Set R)).annihilator ∧ r ∉ p :=
      fun c ↦ IsConcreteLE.not_le_iff_exists.mp (hall c.1 c.2)
    choose r hr_mem hr_not using hall'
    have hprod : (∏ c : s, r c) ∈ p := by
      rw [heq, Submodule.mem_iInf]
      intro c
      rw [Submodule.mem_iInf]
      intro hcs
      have hrc := hr_mem ⟨c, hcs⟩
      rw [Submodule.mem_annihilator] at hrc ⊢
      intro y hy
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ (⟨c, hcs⟩ : s))
      have hy0 : r ⟨c, hcs⟩ * y = 0 := by
        simpa [smul_eq_mul] using hrc y hy
      rw [ht, smul_eq_mul]
      calc r ⟨c, hcs⟩ * t * y = t * (r ⟨c, hcs⟩ * y) := by ring
        _ = 0 := by rw [hy0, mul_zero]
    obtain ⟨c, _, hrcp⟩ := hp.prod_mem_iff.mp hprod
    exact hr_not c hrcp
  obtain ⟨c, hcs, hle⟩ := hex
  have hge : p ≤ (Ideal.span ({c} : Set R)).annihilator := by
    rw [heq]
    exact iInf₂_le c hcs
  have hpeq : p = (Ideal.span ({c} : Set R)).annihilator := le_antisymm hge hle
  have hcolon : p = (⊥ : Submodule R R).colon ({c} : Set R) := by
    ext x
    rw [hpeq, Submodule.mem_annihilator, Submodule.mem_colon_singleton, Submodule.mem_bot,
      smul_eq_mul]
    refine ⟨fun h ↦ by simpa [smul_eq_mul] using h c (Ideal.mem_span_singleton_self c),
      fun h y hy ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [smul_eq_mul]
    calc x * (c * r) = (x * c) * r := by ring
      _ = 0 := by rw [h, zero_mul]
  refine ⟨hp, c, ?_⟩
  rw [← hcolon, hp.radical]

/-- Constructive multiplier reduction (`\label{theornoetherian}`, second proof): over a
Noetherian commutative ring `R`, every nonzero polynomial `g` admits a scalar multiple `b • g ≠ 0`
(hence `b • g ∈ Ideal.span {g}`) whose content annihilator lies in `associatedPrimes R R`. -/
theorem exists_smul_ne_zero_annihilator_contentIdeal_mem_associatedPrimes [IsNoetherianRing R]
    {g : MvPolynomial Λ R} (hg0 : g ≠ 0) :
    ∃ b : R, b • g ≠ 0 ∧ (b • g).contentIdeal.annihilator ∈ associatedPrimes R R := by
  let ℱ : Set (Ideal R) :=
    {I : Ideal R | ∃ x : R, x • g ≠ 0 ∧ I = (x • g).contentIdeal.annihilator}
  have hℱ_ne : ℱ.Nonempty := ⟨g.contentIdeal.annihilator, 1, by simpa using hg0, by simp⟩
  obtain ⟨p, ⟨b, hbg0, rfl⟩, hmax⟩ := wellFounded_gt.has_min ℱ hℱ_ne
  refine ⟨b, hbg0, ?_⟩
  have hp_ne_top : (b • g).contentIdeal.annihilator ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ (b • g).contentIdeal.annihilator := htop ▸ trivial
    rw [MvPolynomial.mem_annihilator_contentIdeal_iff, one_smul] at h1
    exact hbg0 h1
  have hp_prime : (b • g).contentIdeal.annihilator.IsPrime := by
    refine ⟨hp_ne_top, fun {r s} hrs ↦ ?_⟩
    by_cases hs : s ∈ (b • g).contentIdeal.annihilator
    · exact Or.inr hs
    · left
      have hsbg0 : (s * b) • g ≠ 0 := by
        rw [mul_smul]
        exact MvPolynomial.mem_annihilator_contentIdeal_iff.not.mp hs
      have hle : (b • g).contentIdeal.annihilator ≤ ((s * b) • g).contentIdeal.annihilator := by
        intro a ha
        rw [MvPolynomial.mem_annihilator_contentIdeal_iff] at ha ⊢
        calc a • ((s * b) • g) = s • (a • (b • g)) := by rw [mul_smul, smul_comm]
          _ = 0 := by rw [ha, smul_zero]
      have heq : (b • g).contentIdeal.annihilator = ((s * b) • g).contentIdeal.annihilator := by
        refine le_antisymm hle ?_
        by_contra hnot
        have hlt : (b • g).contentIdeal.annihilator < ((s * b) • g).contentIdeal.annihilator :=
          lt_of_le_of_ne hle fun h ↦ hnot h.symm.le
        exact hmax _ ⟨s * b, hsbg0, rfl⟩ hlt
      rw [heq, MvPolynomial.mem_annihilator_contentIdeal_iff, ← mul_smul, ← mul_assoc, mul_smul]
      exact MvPolynomial.mem_annihilator_contentIdeal_iff.mp hrs
  exact exists_mem_associatedPrimes_of_eq_iInf_finset hp_prime hp_ne_top
    (annihilator_contentIdeal_eq_iInf_coeffs (b • g))

/-- **Noetherian Associated-Prime Criterion**: let `R` be a nonzero
Noetherian commutative ring and `E` an ideal of `P = MvPolynomial Λ R`. Then `E` is essential in
`P` if and only if `E ≠ ⊥` and `E ⊓ Ideal.span {f} ≠ ⊥` for all nonzero `f : MvPolynomial Λ R`
with `f.contentIdeal.annihilator ∈ associatedPrimes R R`. -/
theorem isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes [IsNoetherianRing R]
    [Nontrivial R] (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal.annihilator ∈ associatedPrimes R R → E ⊓ Ideal.span {f} ≠ ⊥ := by
  rw [isEssential_iff_forall_annihilator_contentIdeal_ne_bot]
  refine ⟨fun ⟨hE0, hgen⟩ ↦ ⟨hE0, fun f hf0 hf_ass ↦ ?_⟩,
    fun ⟨hE0, hass⟩ ↦ ⟨hE0, fun g hg0 _ ↦ ?_⟩⟩
  · by_cases hbot : f.contentIdeal.annihilator = ⊥
    · have hprime := hf_ass.isPrime
      rw [hbot] at hprime
      have _ : IsDomain R := isDomain_of_isPrime_bot hprime
      have hEss : TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) :=
        (isEssential_iff_ne_bot_of_isDomain E).mpr hE0
      exact ((isEssential_ideal_iff_forall_ne_bot_span_singleton E).mp hEss).2 f hf0
    · exact hgen f hf0 hbot
  · obtain ⟨b, hbg0, hbg_ass⟩ :=
      exists_smul_ne_zero_annihilator_contentIdeal_mem_associatedPrimes hg0
    have hbg_mem : b • g ∈ Ideal.span ({g} : Set (MvPolynomial Λ R)) := by
      rw [smul_eq_C_mul]
      exact Ideal.mem_span_singleton.mpr ⟨C b, mul_comm _ _⟩
    have hle : E ⊓ Ideal.span ({b • g} : Set (MvPolynomial Λ R)) ≤
        E ⊓ Ideal.span ({g} : Set (MvPolynomial Λ R)) :=
      inf_le_inf_left E ((Ideal.span_singleton_le_iff_mem _).mpr hbg_mem)
    intro hbot
    apply hass (b • g) hbg0 hbg_ass
    rw [eq_bot_iff]
    exact hle.trans hbot.le

/-- **Domain Specialization**: if `R` is an integral
domain, then `MvPolynomial Λ R` is an integral domain and an ideal `E` is essential if and only if
`E ≠ ⊥`. -/
theorem isEssential_mvPolynomial_iff_ne_bot_of_isDomain [IsDomain R]
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔ E ≠ ⊥ :=
  isEssential_iff_ne_bot_of_isDomain E

/-- **Test-Class Inclusion**: when `R` is not an
integral domain, `(⊥ : Ideal R) ∉ associatedPrimes R R`, so every polynomial `f ≠ 0` with
`f.contentIdeal.annihilator ∈ associatedPrimes R R` satisfies `f.contentIdeal.annihilator ≠ ⊥`. -/
theorem noetherian_testClass_subset_general_testClass [Nontrivial R] (hnd : ¬ IsDomain R)
    {f : MvPolynomial Λ R} (hf : f.contentIdeal.annihilator ∈ associatedPrimes R R) :
    f.contentIdeal.annihilator ≠ ⊥ := by
  intro hbot
  rw [hbot] at hf
  exact hnd (isDomain_of_isPrime_bot hf.isPrime)

/-- **Finiteness of Associated Primes**: over any
Noetherian ring `R`, `associatedPrimes R R` is finite. -/
theorem finite_associatedPrimes [IsNoetherianRing R] : (associatedPrimes R R).Finite :=
  associatedPrimes.finite R R

/-- **Content Containment in an Associated Prime**: let `R` be a
Noetherian ring that is not an integral domain. If `f : MvPolynomial Λ R` satisfies
`f.contentIdeal.annihilator ∈ associatedPrimes R R`, then `f.contentIdeal ≤ p` for some
`p ∈ associatedPrimes R R`. -/
theorem exists_mem_associatedPrimes_contentIdeal_le [IsNoetherianRing R] [Nontrivial R]
    (hnd : ¬ IsDomain R) {f : MvPolynomial Λ R}
    (hf_ass : f.contentIdeal.annihilator ∈ associatedPrimes R R) :
    ∃ p ∈ associatedPrimes R R, f.contentIdeal ≤ p := by
  have hne_bot : f.contentIdeal.annihilator ≠ ⊥ :=
    noetherian_testClass_subset_general_testClass hnd hf_ass
  obtain ⟨a, ha_ann, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hsub : (f.contentIdeal : Set R) ⊆ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
    intro c hc
    rw [biUnion_associatedPrimes_eq_compl_regular R R]
    intro hreg
    have hac : (fun x ↦ c • x) a = (fun x ↦ c • x) 0 := by
      simp only [smul_eq_mul, mul_zero]
      rw [mul_comm]
      simpa [smul_eq_mul] using Submodule.mem_annihilator.mp ha_ann c hc
    exact ha0 (hreg hac)
  obtain ⟨p, hp_ass, hle⟩ :=
    (Ideal.subset_union_prime_finite (associatedPrimes.finite R R) (f := id) 0 0
      fun _ hp _ _ ↦ hp.isPrime).mp hsub
  exact ⟨p, hp_ass, hle⟩

end NoetherianCoefficients

section SerreS1

variable {R Λ : Type*} [CommRing R]

private lemma annihilator_self_eq_bot : Module.annihilator R R = ⊥ := by
  ext r
  simp only [Module.mem_annihilator, Submodule.mem_bot, smul_eq_mul]
  exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩

/-- Over a Noetherian ring `R` satisfying Serre's condition `(S_1)`, the associated primes of `R`
coincide with the minimal primes of `R`. -/
theorem associatedPrimes_eq_minimalPrimes_of_satisfiesSerreS_one [IsNoetherianRing R]
    (hS1 : Module.SatisfiesSerreS 1 R R) :
    associatedPrimes R R = minimalPrimes R := by
  rw [Module.satisfiesSerreS_one_iff.mp hS1, annihilator_self_eq_bot]

/-- **Serre's Condition `(S_1)` Essentiality Criterion**: let `R` be
a nonzero Noetherian ring satisfying Serre's condition `(S_1)` (`Module.SatisfiesSerreS 1 R R`),
and `E` an ideal of `P = MvPolynomial Λ R`. Then `E` is essential in `P` if and only if `E ≠ ⊥`
and `E ⊓ Ideal.span {f} ≠ ⊥` for all nonzero `f : MvPolynomial Λ R` with
`f.contentIdeal.annihilator ∈ minimalPrimes R`. -/
theorem isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes [IsNoetherianRing R]
    [Nontrivial R] (hS1 : Module.SatisfiesSerreS 1 R R) (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal.annihilator ∈ minimalPrimes R → E ⊓ Ideal.span {f} ≠ ⊥ := by
  rw [isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes,
    associatedPrimes_eq_minimalPrimes_of_satisfiesSerreS_one hS1]

/-- Specialization of `\label{theorconditionS1}` to Noetherian Cohen--Macaulay rings
(`TauCeti.Ring.IsCohenMacaulay R`). -/
theorem isEssential_of_cm [TauCeti.Ring.IsCohenMacaulay R] [Nontrivial R]
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal.annihilator ∈ minimalPrimes R → E ⊓ Ideal.span {f} ≠ ⊥ :=
  isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes
    (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹_› 1) E

/-- Specialization of `\label{theorconditionS1}` to Noetherian reduced rings (`IsReduced R`). -/
theorem isEssential_of_isReduced [IsNoetherianRing R] [IsReduced R] [Nontrivial R]
    (E : Ideal (MvPolynomial Λ R)) :
    TauCeti.IsEssential (E : Submodule (MvPolynomial Λ R) (MvPolynomial Λ R)) ↔
      E ≠ ⊥ ∧ ∀ f : MvPolynomial Λ R, f ≠ 0 →
        f.contentIdeal.annihilator ∈ minimalPrimes R → E ⊓ Ideal.span {f} ≠ ⊥ := by
  rw [isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes]
  have hass_min : associatedPrimes R R = minimalPrimes R := by
    refine Set.Subset.antisymm (fun p hp ↦ hp.mem_minimalPrimes_of_isReduced) ?_
    have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R
    rwa [annihilator_self_eq_bot] at h
  rw [hass_min]

/-- **Content Containment in a Minimal Prime (Section 2.2 Proposition)**: let `R` be a Noetherian
ring satisfying Serre's condition `(S_1)` that is not an integral domain. If
`f : MvPolynomial Λ R` satisfies `f.contentIdeal.annihilator ∈ minimalPrimes R`, then
`f.contentIdeal ≤ p` for some `p ∈ minimalPrimes R`. -/
theorem exists_mem_minimalPrimes_contentIdeal_le [IsNoetherianRing R] [Nontrivial R]
    (hS1 : Module.SatisfiesSerreS 1 R R) (hnd : ¬ IsDomain R) {f : MvPolynomial Λ R}
    (hf_min : f.contentIdeal.annihilator ∈ minimalPrimes R) :
    ∃ p ∈ minimalPrimes R, f.contentIdeal ≤ p := by
  have heq := associatedPrimes_eq_minimalPrimes_of_satisfiesSerreS_one hS1
  rw [← heq] at hf_min ⊢
  exact exists_mem_associatedPrimes_contentIdeal_le hnd hf_min

end SerreS1

end Papers.arxiv_2608_14411
