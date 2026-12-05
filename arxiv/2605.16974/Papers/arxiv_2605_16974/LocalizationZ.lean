module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "n-ary elliptic groups,
   rings, and primes in arithmetic progressions", arXiv:2605.16974,
   https://arxiv.org/abs/2605.16974. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16974.Invertible
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Localization `NEll n ℤ[1/(n+1)]` and Comparison with `NEll n ℤ`

This module formalizes Section 9.2 (`sec:localisation`) of Ilia Pirashvili's preprint
`arXiv:2605.16974`:

## Main declarations & source correspondence

- `IntLoc n`: The localization `ℤ[1/(n+1)]` (`Localization.Away ((n + 1 : ℕ) : ℤ)`), with
  `isUnit_intLoc`, `isDomain_intLoc`, and `isPrincipalIdealRing_intLoc`.
- `intToIntLocHom`, `intToIntLocHom_injective`: Canonical injective `n`-ary elliptic ring
  homomorphism `NEll n ℤ ↪ NEll n ℤ[1/(n+1)]`.
- `prime_intLoc_of_nat_prime`, `isNaryIrreducible_iff_isNaryPrime_intLoc`,
  `isNaryPrime_zeroElem_intLoc`, `isNaryIrreducible_iff_isNaryPrime_iff_associated_prime_intLoc`:
  Equivalence of `∘ₙ`-irreducibles, `∘ₙ`-primes, and associates of rational primes `q ∤ n + 1`
  in `NEll n ℤ[1/(n+1)]` (and primality/non-irreducibility of `zeroElem`).
- `isPrincipalIdeal_intLoc`: Every nonempty `n`-ary ideal of `NEll n ℤ[1/(n+1)]` is principal
  (`Cl_n(ℤ[1/(n+1)]) = 1`).
- `exists_unique_factorization_intLoc`: Existence and uniqueness (up to permutation and
  `∘ₙ`-association) of factorizations into `∘ₙ`-primes for non-absorbing elements.
- `infinite_naryPrimes_intLoc`: Euclid's infinitude of `∘ₙ`-primes in `NEll n ℤ[1/(n+1)]`.
- `mem_range_intToIntLocHom_iff`, `dirichlet_one_iff_infinite_integral_primes_intLoc`,
  `isNaryPrime_intToIntLocHom_iff`, `dirichlet_pm_one_iff_infinite_integral_primes_intLoc`:
  Integrality criteria `Σₙ(p) ≡ 1 [MOD n + 1]` / `±1 [MOD n + 1]` and equivalences with
  Dirichlet's theorem.
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

open NaryEllipticGroup NaryEllipticRing NEll

namespace InvertibleCase

/-! ### Localization `ℤ[1/(n+1)]` and its Arithmetic -/

/-- The localized ring `ℤ[1/(n+1)]`. -/
abbrev IntLoc (n : ℕ) : Type := Localization.Away ((n + 1 : ℕ) : ℤ)

theorem isUnit_intLoc (n : ℕ) : IsUnit ((n + 1 : ℕ) : IntLoc n) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := IntLoc n) ((n + 1 : ℕ) : ℤ)
  simpa [map_natCast] using h

private lemma algebraMap_intLoc_injective (n : ℕ) :
    Function.Injective (algebraMap ℤ (IntLoc n)) := by
  refine IsLocalization.injective (M := Submonoid.powers ((n + 1 : ℕ) : ℤ)) (IntLoc n) ?_
  rintro z ⟨k, hk⟩
  have hne0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  rw [← hk]
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hne0)

instance isDomain_intLoc (n : ℕ) : IsDomain (IntLoc n) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers ((n + 1 : ℕ) : ℤ))
    (IntLoc n) (by
      rintro z ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (by positivity)))

/-- The localized ring `ℤ[1/(n+1)]` is a principal ideal domain. -/
instance isPrincipalIdealRing_intLoc (n : ℕ) : IsPrincipalIdealRing (IntLoc n) where
  principal I := by
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (Ideal.comap (algebraMap ℤ (IntLoc n)) I)
    refine ⟨algebraMap ℤ (IntLoc n) a, ?_⟩
    have hmap : Ideal.map (algebraMap ℤ (IntLoc n))
        (Ideal.comap (algebraMap ℤ (IntLoc n)) I) = I := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) fun x hx ↦ ?_
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers ((n + 1 : ℕ) : ℤ)) x
      have hr : algebraMap ℤ (IntLoc n) r ∈ I := by
        rw [← hrs]
        exact I.mul_mem_right (algebraMap ℤ (IntLoc n) s.1) hx
      have hrmem : r ∈ Ideal.comap (algebraMap ℤ (IntLoc n)) I := hr
      have hmap_r : algebraMap ℤ (IntLoc n) r ∈
          Ideal.map (algebraMap ℤ (IntLoc n)) (Ideal.comap (algebraMap ℤ (IntLoc n)) I) :=
        Ideal.mem_map_of_mem _ hrmem
      have hs_unit : IsUnit (algebraMap ℤ (IntLoc n) s.1) :=
        IsLocalization.map_units (IntLoc n) s
      have heq : x = algebraMap ℤ (IntLoc n) r * ((hs_unit.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by
        calc
          x = x * 1 := (mul_one x).symm
          _ = x * (algebraMap ℤ (IntLoc n) s.1 *
                ((hs_unit.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n)) := by
              rw [hs_unit.mul_val_inv]
          _ = (x * algebraMap ℤ (IntLoc n) s.1) *
                ((hs_unit.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by rw [mul_assoc]
          _ = algebraMap ℤ (IntLoc n) r *
                ((hs_unit.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by rw [hrs]
      rw [heq]
      exact Ideal.mul_mem_right _ _ hmap_r
    rw [← hmap, ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]

/-- Canonical injective embedding `NEll n ℤ → NEll n ℤ[1/(n+1)]`. -/
noncomputable def intToIntLocHom (n : ℕ) [Fact (2 ≤ n)] :
    NaryEllipticRingHom n (NEll n ℤ) (NEll n (IntLoc n)) :=
  NEll.map (algebraMap ℤ (IntLoc n))

theorem intToIntLocHom_injective (n : ℕ) [Fact (2 ≤ n)] :
    Function.Injective (intToIntLocHom n) := by
  intro ⟨x⟩ ⟨y⟩ hxy
  apply ext
  exact algebraMap_intLoc_injective n (congrArg NEll.val hxy)

private theorem prime_intCast_intLoc {n q : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ n + 1) :
    Prime (q : IntLoc n) := by
  have hprime_z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hdisj : Disjoint (Submonoid.powers ((n + 1 : ℕ) : ℤ) : Set ℤ)
      (Ideal.span {(q : ℤ)} : Set ℤ) := by
    rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ hmem
    have hdvd_pow : (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) ^ k :=
      Ideal.mem_span_singleton.mp hmem
    have hdvd_nat : q ∣ (n + 1) ^ k := by exact_mod_cast hdvd_pow
    exact hndvd (hq.dvd_of_dvd_pow hdvd_nat)
  have hprime_span : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hprime_z.ne_zero).mpr hprime_z
  have hmap_prime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers ((n + 1 : ℕ) : ℤ)) (IntLoc n) (Ideal.span {(q : ℤ)}) hprime_span hdisj
  have hspan : Ideal.map (algebraMap ℤ (IntLoc n)) (Ideal.span {(q : ℤ)}) =
      Ideal.span {(q : IntLoc n)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  rw [hspan] at hmap_prime
  exact (Ideal.span_singleton_prime (by
    intro h0
    have hq0 : (q : ℤ) = 0 := algebraMap_intLoc_injective n (by simpa using h0)
    exact hprime_z.ne_zero hq0)).mp hmap_prime

/-- In `NEll n ℤ[1/(n+1)]`, any element `p` whose norm `Σₙ(p)` is a rational prime `q ∤ n + 1`
is `∘ₙ`-prime. -/
theorem prime_intLoc_of_nat_prime (n : ℕ) [Fact (2 ≤ n)] {q : ℕ} (hq : q.Prime)
    (hndvd : ¬ q ∣ n + 1) :
    IsNaryPrime n ((sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm (q : IntLoc n)) := by
  let p := (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm (q : IntLoc n)
  have hp_sig : sigmaVal n p = (q : IntLoc n) :=
    (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).apply_symm_apply _
  have hprime_intLoc : Prime (q : IntLoc n) := prime_intCast_intLoc hq hndvd
  rw [isNaryPrime_iff_sigmaVal, hp_sig]
  refine ⟨hprime_intLoc.not_isUnit, fun s t _ _ hst ↦ ?_⟩
  exact hprime_intLoc.dvd_or_dvd hst

/-- In `NEll n ℤ[1/(n+1)]`, `∘ₙ`-irreducibility equals `∘ₙ`-primality for all non-absorbing
elements `p`. -/
theorem isNaryIrreducible_iff_isNaryPrime_intLoc (n : ℕ) [Fact (2 ≤ n)]
    (p : NEll n (IntLoc n)) (hp0 : sigmaVal n p ≠ 0) :
    IsNaryIrreducible n p ↔ IsNaryPrime n p := by
  have hirr_iff : IsNaryIrreducible n p ↔ Irreducible (sigmaVal n p) := by
    rw [IsNaryIrreducible, isCircUnit_iff_isUnit_sigmaVal, irreducible_iff]
    constructor
    · rintro ⟨hnu, hfac⟩
      refine ⟨hnu, fun {a b} hab ↦ ?_⟩
      let xa := (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm a
      let xb := (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm b
      have hcirc : p = NaryEllipticRing.circ n xa xb := by
        apply (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).injective
        change sigmaVal n p = sigmaVal n (circFun n xa xb)
        rw [sigmaVal_circ, sigmaVal_sigmaNormEquiv_symm, sigmaVal_sigmaNormEquiv_symm, hab]
      have hres := hfac xa xb hcirc
      rw [isCircUnit_iff_isUnit_sigmaVal, isCircUnit_iff_isUnit_sigmaVal,
        sigmaVal_sigmaNormEquiv_symm, sigmaVal_sigmaNormEquiv_symm] at hres
      exact hres
    · rintro ⟨hnu, hfac⟩
      refine ⟨hnu, fun a b hab ↦ ?_⟩
      have hsig : sigmaVal n p = sigmaVal n a * sigmaVal n b := by
        rw [hab]; exact sigmaVal_circ n a b
      simpa only [isCircUnit_iff_isUnit_sigmaVal] using hfac hsig
  have hpr_iff : IsNaryPrime n p ↔ Prime (sigmaVal n p) := by
    rw [isNaryPrime_iff_sigmaVal]
    constructor
    · rintro ⟨hnu, hp⟩
      exact ⟨hp0, hnu, fun a b hab ↦ hp a b ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm a,
        (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).apply_symm_apply a⟩
        ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm b,
          (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).apply_symm_apply b⟩ hab⟩
    · intro hp
      exact ⟨hp.not_isUnit, fun s t _ _ hst ↦ hp.dvd_or_dvd hst⟩
  rw [hirr_iff, hpr_iff]
  refine ⟨fun hirr ↦ ?_, Prime.irreducible⟩
  have hmax : (Ideal.span {sigmaVal n p}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  exact (Ideal.span_singleton_prime hp0).mp hmax.isPrime

/-- Complete classification of `∘ₙ`-irreducibles and `∘ₙ`-primes in `NEll n ℤ[1/(n+1)]`:
for any non-absorbing `p`, `IsNaryIrreducible n p ↔ IsNaryPrime n p ↔ ∃ q : ℕ, q.Prime ∧
¬ q ∣ n + 1 ∧ Associated (sigmaVal n p) (q : IntLoc n)`. -/
theorem isNaryIrreducible_iff_isNaryPrime_iff_associated_prime_intLoc (n : ℕ) [Fact (2 ≤ n)]
    (p : NEll n (IntLoc n)) (hp0 : sigmaVal n p ≠ 0) :
    (IsNaryIrreducible n p ↔ IsNaryPrime n p) ∧
    (IsNaryPrime n p ↔ ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n + 1 ∧
      Associated (sigmaVal n p) (q : IntLoc n)) := by
  refine ⟨isNaryIrreducible_iff_isNaryPrime_intLoc n p hp0, ?_⟩
  have hpr_iff : IsNaryPrime n p ↔ Prime (sigmaVal n p) := by
    rw [isNaryPrime_iff_sigmaVal]
    exact ⟨fun ⟨hnu, hp⟩ ↦ ⟨hp0, hnu, fun a b hab ↦
      hp a b ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm a,
        (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).apply_symm_apply a⟩
        ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm b,
          (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).apply_symm_apply b⟩ hab⟩,
      fun hp ↦ ⟨hp.not_isUnit, fun s t _ _ hst ↦ hp.dvd_or_dvd hst⟩⟩
  rw [hpr_iff]
  constructor
  · intro hpr
    obtain ⟨⟨r, s⟩, hrs⟩ :=
      IsLocalization.surj (Submonoid.powers ((n + 1 : ℕ) : ℤ)) (sigmaVal n p)
    have hs_u : IsUnit (algebraMap ℤ (IntLoc n) s.1) := IsLocalization.map_units (IntLoc n) s
    have hassoc_r : Associated (sigmaVal n p) (algebraMap ℤ (IntLoc n) r) :=
      ⟨hs_u.unit, by simpa [mul_comm] using hrs⟩
    have hpr_r : Prime (algebraMap ℤ (IntLoc n) r) := (hassoc_r.prime_iff).mp hpr
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; simp at hpr_r
    have habs_pos : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
    let m : ℕ := r.natAbs
    have hm_cast : (m : IntLoc n) = algebraMap ℤ (IntLoc n) (m : ℤ) := by
      simp [map_natCast]
    have hm_assoc : Associated (algebraMap ℤ (IntLoc n) r) (m : IntLoc n) := by
      rcases Int.natAbs_eq r with hr_eq | hr_eq
      · rw [hm_cast]
        have hr_m : r = (m : ℤ) := hr_eq
        rw [hr_m]
      · refine ⟨(-1 : (IntLoc n)ˣ), ?_⟩
        rw [hm_cast]
        have hm_z : (m : ℤ) = -r := by linarith
        rw [hm_z, map_neg]
        simp
    have hpr_m : Prime (m : IntLoc n) := (hm_assoc.prime_iff).mp hpr_r
    have hprod_m : (m : IntLoc n) =
        ∏ q ∈ m.primeFactors, (q : IntLoc n) ^ m.factorization q := by
      have hm_nat : m = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
        (Nat.prod_factorization_pow_eq_self habs_pos).symm
      have hcast := congrArg (Nat.cast : ℕ → IntLoc n) hm_nat
      simpa using hcast
    have hex : ∃ q ∈ m.primeFactors, (q : IntLoc n) ∣ (m : IntLoc n) ∧
        Prime (q : IntLoc n) ∧ ¬ q ∣ n + 1 := by
      have hnot_all : ¬ ∀ q ∈ m.primeFactors, q ∣ n + 1 := by
        intro hall
        have hu_prod : IsUnit (m : IntLoc n) := by
          rw [hprod_m]
          have hfin_u : ∀ s : Finset ℕ, (∀ q ∈ s, q ∣ n + 1) →
              IsUnit (∏ q ∈ s, (q : IntLoc n) ^ m.factorization q) := by
            intro s hs
            induction s using Finset.induction with
            | empty => simp [isUnit_one]
            | @insert q s hqs ihs =>
              rw [Finset.prod_insert hqs]
              refine IsUnit.mul (IsUnit.pow _ ?_)
                (ihs fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
              have hq_dvd := hs q (Finset.mem_insert_self q s)
              have hq_int : (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hq_dvd
              have hu_np1 : IsUnit (algebraMap ℤ (IntLoc n) ((n + 1 : ℕ) : ℤ)) := by
                simpa [map_natCast] using isUnit_intLoc n
              have hq_loc : (q : IntLoc n) ∣ algebraMap ℤ (IntLoc n) ((n + 1 : ℕ) : ℤ) := by
                simpa [map_natCast] using map_dvd (algebraMap ℤ (IntLoc n)) hq_int
              exact isUnit_of_dvd_unit hq_loc hu_np1
          exact hfin_u m.primeFactors hall
        exact hpr_m.not_isUnit hu_prod
      push Not at hnot_all
      rcases hnot_all with ⟨q, hq_mem, hq_ndvd⟩
      have hq_p := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
      refine ⟨q, hq_mem, ?_, prime_intCast_intLoc hq_p hq_ndvd, hq_ndvd⟩
      rcases hq_dvd_m with ⟨k, hk⟩
      exact ⟨(k : IntLoc n), by simpa using congrArg (Nat.cast : ℕ → IntLoc n) hk⟩
    rcases hex with ⟨q, hq_mem, hq_dvd, hq_loc_pr, hq_ndvd⟩
    have hq_p := Nat.prime_of_mem_primeFactors hq_mem
    have hq_assoc_m : Associated (q : IntLoc n) (m : IntLoc n) := by
      rcases hq_dvd with ⟨k, hk⟩
      have hdiv2 := hpr_m.dvd_or_dvd (⟨1, by rw [← hk, mul_one]⟩ :
        (m : IntLoc n) ∣ (q : IntLoc n) * k)
      rcases hdiv2 with hmq | hmk
      · exact associated_of_dvd_dvd ⟨k, hk⟩ hmq
      · exfalso
        rcases hmk with ⟨t, ht⟩
        have hm_eq : (m : IntLoc n) = (m : IntLoc n) * ((q : IntLoc n) * t) := by
          calc
            (m : IntLoc n) = (q : IntLoc n) * k := hk
            _ = (q : IntLoc n) * ((m : IntLoc n) * t) := by rw [ht]
            _ = (m : IntLoc n) * ((q : IntLoc n) * t) := by ring
        have hm0 : (m : IntLoc n) ≠ 0 := hpr_m.ne_zero
        have huqt : (q : IntLoc n) * t = 1 := mul_left_cancel₀ hm0 (by simpa using hm_eq.symm)
        exact hq_loc_pr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨t, huqt⟩)
    refine ⟨q, hq_p, hq_ndvd, ?_⟩
    exact (hassoc_r.trans hm_assoc).trans hq_assoc_m.symm
  · rintro ⟨q, hq, hndvd, hassoc⟩
    exact (hassoc.prime_iff).mpr (prime_intCast_intLoc hq hndvd)

/-- Every nonempty `n`-ary elliptic ideal of `NEll n ℤ[1/(n+1)]` is principal (equivalently
`Cl_n(ℤ[1/(n+1)]) = 1`). -/
theorem isPrincipalIdeal_intLoc (n : ℕ) [Fact (2 ≤ n)]
    (I : NaryEllipticIdeal n (NEll n (IntLoc n)))
    (hne : (I : Set (NEll n (IntLoc n))).Nonempty) :
    ∃ a : NEll n (IntLoc n), I = NaryEllipticIdeal.principal n a := by
  obtain ⟨fa, rfl, _⟩ := existsUnique_liftIdeal_of_isUnit (isUnit_intLoc n) I hne
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal fa
  let a : NEll n (IntLoc n) := (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm g
  refine ⟨a, ?_⟩
  ext x
  change x ∈ liftIdeal n fa ↔ x ∈ NaryEllipticIdeal.principal n a
  rw [mem_liftIdeal, hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton,
    NaryEllipticIdeal.mem_principal, circDvd_iff_sigmaVal_dvd]
  have hag : sigmaVal n a = g := sigmaVal_sigmaNormEquiv_symm (isUnit_intLoc n) g
  rw [hag]

private theorem prime_dvd_list_prod {R : Type*} [CommMonoidWithZero R] {p : R}
    (hp : Prime p) : ∀ {l : List R}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_or_dvd h with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · rcases prime_dvd_list_prod hp hxs with ⟨q, hqm, hqp⟩
      exact ⟨q, List.mem_cons_of_mem x hqm, hqp⟩

private theorem split_nat_primes_intLoc (n : ℕ) :
    ∀ l : List ℕ, (∀ q ∈ l, q.Prime) →
      ∃ (u : IntLoc n) (good : List ℕ),
        IsUnit u ∧ (∀ q ∈ good, q.Prime ∧ ¬ q ∣ n + 1) ∧
        ((l.map (fun q : ℕ ↦ (q : IntLoc n))).prod =
          u * (good.map (fun q : ℕ ↦ (q : IntLoc n))).prod)
  | [], _ => ⟨1, [], isUnit_one, fun _ h ↦ absurd h List.not_mem_nil, by simp⟩
  | q :: qs, hq => by
    have hq_p : q.Prime := hq q List.mem_cons_self
    obtain ⟨u, good, hu, hgood, hprod⟩ :=
      split_nat_primes_intLoc n qs fun r hr ↦ hq r (List.mem_cons_of_mem q hr)
    by_cases hdvd : q ∣ n + 1
    · have hqu : IsUnit (q : IntLoc n) := by
        have hq_int : (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hdvd
        have hq_loc : (q : IntLoc n) ∣ algebraMap ℤ (IntLoc n) ((n + 1 : ℕ) : ℤ) := by
          simpa [map_natCast] using map_dvd (algebraMap ℤ (IntLoc n)) hq_int
        exact isUnit_of_dvd_unit hq_loc (by simpa [map_natCast] using isUnit_intLoc n)
      refine ⟨(q : IntLoc n) * u, good, hqu.mul hu, hgood, ?_⟩
      simp only [List.map_cons, List.prod_cons, hprod]
      ring
    · refine ⟨u, q :: good, hu, fun r hr ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨hq_p, hdvd⟩
        · exact hgood r hr'
      · simp only [List.map_cons, List.prod_cons, hprod]
        ring

/-- Unique factorization in `NEll n ℤ[1/(n+1)]`: every non-absorbing element `x` factors
as a `∘ₙ`-unit times a product of non-absorbing `∘ₙ`-primes, and any two factorizations into
non-absorbing `∘ₙ`-primes agree up to permutation and `∘ₙ`-association. -/
theorem exists_unique_factorization_intLoc (n : ℕ) [Fact (2 ≤ n)]
    (x : NEll n (IntLoc n)) (hx0 : sigmaVal n x ≠ 0) :
    (∃ (u : NEll n (IntLoc n)) (factors : List (NEll n (IntLoc n))),
      IsCircUnit n u ∧ (∀ p ∈ factors, IsNaryPrime n p ∧ sigmaVal n p ≠ 0) ∧
        x = NaryEllipticRing.circ n u (NaryEllipticRing.circProd n factors)) ∧
    (∀ l₁ l₂ : List (NEll n (IntLoc n)),
      (∀ p ∈ l₁, IsNaryPrime n p ∧ sigmaVal n p ≠ 0) →
      (∀ p ∈ l₂, IsNaryPrime n p ∧ sigmaVal n p ≠ 0) →
      IsCircAssociate n (NaryEllipticRing.circProd n l₁) (NaryEllipticRing.circProd n l₂) →
      ∃ l₂' : List (NEll n (IntLoc n)),
        l₂'.Perm l₂ ∧ List.Forall₂ (IsCircAssociate n) l₁ l₂') := by
  have to_ufm_assoc : ∀ a b : NEll n (IntLoc n),
      IsCircAssociate n a b ↔ Associated (sigmaVal n a) (sigmaVal n b) := by
    intro a b
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [isCircUnit_iff_isUnit_sigmaVal] at hu
      rcases hu with ⟨u', hu'⟩
      refine ⟨u'⁻¹, ?_⟩
      change sigmaVal n (circFun n b u) * ((u'⁻¹ : (IntLoc n)ˣ) : IntLoc n) = sigmaVal n b
      rw [sigmaVal_circ, ← hu', mul_assoc, Units.mul_inv, mul_one]
    · rintro ⟨u', hu'⟩
      refine ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm
          ((u'⁻¹ : (IntLoc n)ˣ) : IntLoc n), ?_, ?_⟩
      · rw [isCircUnit_iff_isUnit_sigmaVal, sigmaVal_sigmaNormEquiv_symm]
        exact u'⁻¹.isUnit
      · apply (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).injective
        change sigmaVal n a = sigmaVal n (circFun n b _)
        rw [sigmaVal_circ, sigmaVal_sigmaNormEquiv_symm, ← hu', mul_assoc, Units.mul_inv, mul_one]
  have sig_prod : ∀ l : List (NEll n (IntLoc n)),
      sigmaVal n (NaryEllipticRing.circProd n l) = (l.map (sigmaVal n)).prod := by
    intro l
    induction l with
    | nil =>
      simp only [NaryEllipticRing.circProd_nil, List.map_nil, List.prod_nil]
      exact sigmaVal_zero n
    | cons a as ih =>
      rw [NaryEllipticRing.circProd_cons]
      change sigmaVal n (circFun n a (NaryEllipticRing.circProd n as)) = _
      rw [sigmaVal_circ, ih]
      simp
  have pr_iff : ∀ p : NEll n (IntLoc n),
      (IsNaryPrime n p ∧ sigmaVal n p ≠ 0) ↔ Prime (sigmaVal n p) := by
    intro p
    rw [isNaryPrime_iff_sigmaVal]
    constructor
    · rintro ⟨⟨hnu, hp⟩, hp0⟩
      exact ⟨hp0, hnu, fun a b hab ↦
        hp a b ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm a,
            sigmaVal_sigmaNormEquiv_symm (isUnit_intLoc n) a⟩
          ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm b,
            sigmaVal_sigmaNormEquiv_symm (isUnit_intLoc n) b⟩ hab⟩
    · intro hp
      exact ⟨⟨hp.not_isUnit, fun s t _ _ hst ↦ hp.dvd_or_dvd hst⟩, hp.ne_zero⟩
  constructor
  · obtain ⟨⟨r, s⟩, hrs⟩ :=
      IsLocalization.surj (Submonoid.powers ((n + 1 : ℕ) : ℤ)) (sigmaVal n x)
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hrs
      have hs_u : IsUnit (algebraMap ℤ (IntLoc n) s.1) := IsLocalization.map_units (IntLoc n) s
      exact hx0 (hs_u.mul_left_eq_zero.mp hrs)
    have hs_u : IsUnit (algebraMap ℤ (IntLoc n) s.1) := IsLocalization.map_units (IntLoc n) s
    obtain ⟨u_bad, ps_good, hu_bad, hps_good, hsplit_prod⟩ :=
      split_nat_primes_intLoc n r.natAbs.primeFactorsList
        (fun q hq ↦ Nat.prime_of_mem_primeFactorsList hq)
    have hr_nat_eq : (r.natAbs : IntLoc n) =
        u_bad * (ps_good.map (fun q : ℕ ↦ (q : IntLoc n))).prod := by
      have hnat : r.natAbs = r.natAbs.primeFactorsList.prod :=
        (Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr hr0)).symm
      have hcast : (r.natAbs : IntLoc n) =
          (r.natAbs.primeFactorsList.map (fun q : ℕ ↦ (q : IntLoc n))).prod := by
        conv_lhs => rw [hnat]
        rw [Nat.cast_list_prod]
      rwa [← hcast] at hsplit_prod
    let sign_u : IntLoc n := if 0 ≤ r then 1 else -1
    have hsign_u : IsUnit sign_u := by
      dsimp only [sign_u]
      split_ifs
      · exact isUnit_one
      · exact isUnit_iff_exists_inv.mpr ⟨-1, by ring⟩
    have hr_eq : algebraMap ℤ (IntLoc n) r = sign_u * (r.natAbs : IntLoc n) := by
      dsimp only [sign_u]
      split_ifs with h0
      · rw [one_mul]
        have hr_abs : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg h0
        calc
          algebraMap ℤ (IntLoc n) r = algebraMap ℤ (IntLoc n) (r.natAbs : ℤ) := by rw [hr_abs]
          _ = (r.natAbs : IntLoc n) := by simp
      · rcases Int.natAbs_eq r with hr_pos | hr_neg
        · exfalso; omega
        · calc
            algebraMap ℤ (IntLoc n) r = algebraMap ℤ (IntLoc n) (-(r.natAbs : ℤ)) := by
              rw [← hr_neg]
            _ = -(r.natAbs : IntLoc n) := by simp [map_neg]
            _ = -1 * (r.natAbs : IntLoc n) := by ring
    let factors : List (NEll n (IntLoc n)) :=
      List.map (fun q : ℕ ↦ (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm (q : IntLoc n))
        ps_good
    let u_val : IntLoc n := sign_u * u_bad * ((hs_u.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n)
    have hu_val : IsUnit u_val := (hsign_u.mul hu_bad).mul hs_u.unit⁻¹.isUnit
    refine ⟨(sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm u_val, factors, ?_, ?_, ?_⟩
    · rw [isCircUnit_iff_isUnit_sigmaVal, sigmaVal_sigmaNormEquiv_symm]
      exact hu_val
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨q, hq_mem, rfl⟩
      have hqp := hps_good q hq_mem
      refine ⟨prime_intLoc_of_nat_prime n hqp.1 hqp.2, ?_⟩
      rw [sigmaVal_sigmaNormEquiv_symm]
      exact (prime_intCast_intLoc hqp.1 hqp.2).ne_zero
    · apply (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).injective
      change sigmaVal n x = sigmaVal n (circFun n
        ((sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm u_val)
        (NaryEllipticRing.circProd n factors))
      rw [sigmaVal_circ, sigmaVal_sigmaNormEquiv_symm, sig_prod]
      have hfac_prod : (factors.map (sigmaVal n)).prod =
          (ps_good.map (fun q : ℕ ↦ (q : IntLoc n))).prod := by
        simp [factors, List.map_map, Function.comp_def, sigmaVal_sigmaNormEquiv_symm]
      rw [hfac_prod]
      calc
        sigmaVal n x = sigmaVal n x * (algebraMap ℤ (IntLoc n) s.1 *
              ((hs_u.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n)) := by
            rw [hs_u.mul_val_inv, mul_one]
        _ = (sigmaVal n x * algebraMap ℤ (IntLoc n) s.1) *
              ((hs_u.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by rw [mul_assoc]
        _ = algebraMap ℤ (IntLoc n) r * ((hs_u.unit⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by
            rw [hrs]
        _ = u_val * (ps_good.map (fun q : ℕ ↦ (q : IntLoc n))).prod := by
            rw [hr_eq, hr_nat_eq]; dsimp only [u_val]; ring
  · intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ hl₂ hassoc
      rw [to_ufm_assoc, sig_prod, sig_prod] at hassoc
      cases l₂ with
      | nil => exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
      | cons b bs =>
        exfalso
        rcases hassoc with ⟨u, hu⟩
        simp only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons] at hu
        have hunit_b : IsUnit (sigmaVal n b) :=
          isUnit_iff_exists_inv.mpr ⟨(bs.map (sigmaVal n)).prod * ((u⁻¹ : (IntLoc n)ˣ) : IntLoc n),
            by
              calc
                sigmaVal n b * ((bs.map (sigmaVal n)).prod * ((u⁻¹ : (IntLoc n)ˣ) : IntLoc n))
                  = (sigmaVal n b * (bs.map (sigmaVal n)).prod) *
                      ((u⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by ring
                _ = (u : IntLoc n) * ((u⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by rw [← hu]
                _ = 1 := Units.mul_inv u⟩
        exact ((pr_iff b).mp (hl₂ b List.mem_cons_self)).not_isUnit hunit_b
    | cons a as ih =>
      intro l₂ hl₁ hl₂ hassoc
      have ha_pr : Prime (sigmaVal n a) := (pr_iff a).mp (hl₁ a List.mem_cons_self)
      rw [to_ufm_assoc, sig_prod, sig_prod] at hassoc
      have hdvd_prod : sigmaVal n a ∣ (l₂.map (sigmaVal n)).prod := by
        rcases hassoc with ⟨u, hu⟩
        refine ⟨(as.map (sigmaVal n)).prod * (u : IntLoc n), ?_⟩
        calc
          (l₂.map (sigmaVal n)).prod
            = (sigmaVal n a * (as.map (sigmaVal n)).prod) * (u : IntLoc n) := by
                simpa [List.map_cons, List.prod_cons] using hu.symm
          _ = sigmaVal n a * ((as.map (sigmaVal n)).prod * (u : IntLoc n)) := by ring
      obtain ⟨sb, hsb_mem, ha_dvd_sb⟩ := prime_dvd_list_prod ha_pr hdvd_prod
      rw [List.mem_map] at hsb_mem
      rcases hsb_mem with ⟨b, hb_mem, rfl⟩
      have hb_pr : Prime (sigmaVal n b) := (pr_iff b).mp (hl₂ b hb_mem)
      have ha_assoc_b : Associated (sigmaVal n a) (sigmaVal n b) := by
        rcases ha_dvd_sb with ⟨k, hk⟩
        rcases hb_pr.irreducible.isUnit_or_isUnit hk with hau | hku
        · exact absurd hau ha_pr.not_isUnit
        · exact ⟨hku.unit, hk.symm⟩
      rcases List.append_of_mem hb_mem with ⟨l₂a, l₂b, rfl⟩
      have htail_assoc : Associated (as.map (sigmaVal n)).prod
          ((l₂a ++ l₂b).map (sigmaVal n)).prod := by
        rcases hassoc with ⟨u, hu⟩
        rcases ha_assoc_b with ⟨v, hv⟩
        have hprod2 : ((l₂a ++ b :: l₂b).map (sigmaVal n)).prod =
            sigmaVal n b * ((l₂a ++ l₂b).map (sigmaVal n)).prod := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          ring
        have h1 : sigmaVal n a * (as.map (sigmaVal n)).prod * (u : IntLoc n) =
            sigmaVal n b * ((l₂a ++ l₂b).map (sigmaVal n)).prod := by
          rw [← hprod2]
          simpa [List.map_cons, List.prod_cons] using hu
        have h2 : sigmaVal n a * ((as.map (sigmaVal n)).prod * (u : IntLoc n)) =
            sigmaVal n a * ((v : IntLoc n) * ((l₂a ++ l₂b).map (sigmaVal n)).prod) := by
          calc
            sigmaVal n a * ((as.map (sigmaVal n)).prod * (u : IntLoc n))
              = sigmaVal n a * (as.map (sigmaVal n)).prod * (u : IntLoc n) := by ring
            _ = sigmaVal n b * ((l₂a ++ l₂b).map (sigmaVal n)).prod := h1
            _ = (sigmaVal n a * (v : IntLoc n)) * ((l₂a ++ l₂b).map (sigmaVal n)).prod := by
                  rw [hv]
            _ = sigmaVal n a * ((v : IntLoc n) * ((l₂a ++ l₂b).map (sigmaVal n)).prod) := by
                  ring
        have h3 : (as.map (sigmaVal n)).prod * (u : IntLoc n) =
            (v : IntLoc n) * ((l₂a ++ l₂b).map (sigmaVal n)).prod :=
          mul_left_cancel₀ ha_pr.ne_zero h2
        refine ⟨u * v⁻¹, ?_⟩
        calc
          (as.map (sigmaVal n)).prod * ((u * v⁻¹ : (IntLoc n)ˣ) : IntLoc n)
            = ((as.map (sigmaVal n)).prod * (u : IntLoc n)) *
                ((v⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by
                simp [Units.val_mul, mul_assoc]
          _ = ((v : IntLoc n) * ((l₂a ++ l₂b).map (sigmaVal n)).prod) *
                ((v⁻¹ : (IntLoc n)ˣ) : IntLoc n) := by rw [h3]
          _ = ((l₂a ++ l₂b).map (sigmaVal n)).prod *
                ((v : IntLoc n) * ((v⁻¹ : (IntLoc n)ˣ) : IntLoc n)) := by ring
          _ = ((l₂a ++ l₂b).map (sigmaVal n)).prod * 1 := by rw [Units.mul_inv]
          _ = ((l₂a ++ l₂b).map (sigmaVal n)).prod := mul_one _
      have htail_circ : IsCircAssociate n (NaryEllipticRing.circProd n as)
          (NaryEllipticRing.circProd n (l₂a ++ l₂b)) := by
        rw [to_ufm_assoc, sig_prod, sig_prod]
        exact htail_assoc
      have hl₁_tail : ∀ p ∈ as, IsNaryPrime n p ∧ sigmaVal n p ≠ 0 :=
        fun p hp ↦ hl₁ p (List.mem_cons_of_mem a hp)
      have hl₂_tail : ∀ p ∈ l₂a ++ l₂b, IsNaryPrime n p ∧ sigmaVal n p ≠ 0 := by
        intro p hp
        refine hl₂ p ?_
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem b h)
      obtain ⟨l₂', hl₂'_perm, hl₂'_rel⟩ := ih (l₂a ++ l₂b) hl₁_tail hl₂_tail htail_circ
      refine ⟨b :: l₂', ?_, ?_⟩
      · exact (List.Perm.cons b hl₂'_perm).trans List.perm_middle.symm
      · exact List.Forall₂.cons ((to_ufm_assoc a b).mpr ha_assoc_b) hl₂'_rel

/-- There are infinitely many `∘ₙ`-primes in `NEll n ℤ[1/(n+1)]` (by Euclid's infinitude of
rational primes, since at most finitely many primes divide `n + 1`). -/
theorem infinite_naryPrimes_intLoc (n : ℕ) [Fact (2 ≤ n)] :
    Set.Infinite { p : NEll n (IntLoc n) | IsNaryPrime n p } := by
  have hf : Set.Infinite { q : ℕ | q.Prime ∧ ¬ q ∣ n + 1 } := by
    have hinf : Set.Infinite { q : ℕ | q.Prime } := Nat.infinite_setOfPred_prime
    have hfin : { q : ℕ | q ∣ n + 1 }.Finite := (Nat.divisors (n + 1)).finite_toSet.subset
      fun q hq ↦ Nat.mem_divisors.mpr ⟨hq, by omega⟩
    exact (hinf.sdiff hfin).mono fun q hq ↦ by exact ⟨hq.1, hq.2⟩
  refine Set.Infinite.image (f := fun q : ℕ ↦
    (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm (q : IntLoc n)) ?_ hf |>.mono ?_
  · intro q₁ _ q₂ _ heq
    have hsig : (q₁ : IntLoc n) = (q₂ : IntLoc n) := by
      have := congrArg (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)) heq
      simpa using this
    have hsig' : algebraMap ℤ (IntLoc n) (q₁ : ℤ) = algebraMap ℤ (IntLoc n) (q₂ : ℤ) := by
      simpa [map_natCast] using hsig
    exact_mod_cast algebraMap_intLoc_injective n hsig'
  · rintro _ ⟨q, ⟨hq, hndvd⟩, rfl⟩
    exact prime_intLoc_of_nat_prime n hq hndvd

/-- An element `p : NEll n ℤ[1/(n+1)]` with `Σₙ(p) = (q : IntLoc n)` lies in the image of
`NEll n ℤ → NEll n ℤ[1/(n+1)]` iff `((n + 1 : ℕ) : ℤ) ∣ q - 1` (i.e., `q ≡ 1 (mod n + 1)`). -/
theorem mem_range_intToIntLocHom_iff (n : ℕ) [Fact (2 ≤ n)] (p : NEll n (IntLoc n))
    {q : ℤ} (hq : sigmaVal n p = (q : IntLoc n)) :
    p ∈ Set.range (intToIntLocHom n) ↔ ((n + 1 : ℕ) : ℤ) ∣ q - 1 := by
  have hinj := algebraMap_intLoc_injective n
  constructor
  · rintro ⟨a, rfl⟩
    have hsig : algebraMap ℤ (IntLoc n) (sigmaVal n a) = algebraMap ℤ (IntLoc n) q := by
      have h1 : sigmaVal n (intToIntLocHom n a) = algebraMap ℤ (IntLoc n) (sigmaVal n a) := by
        change 1 - ((n + 1 : ℕ) : IntLoc n) * (algebraMap ℤ (IntLoc n) a.val) =
          algebraMap ℤ (IntLoc n) (1 - ((n + 1 : ℕ) : ℤ) * a.val)
        simp [map_sub, map_one, map_mul]
      rw [← h1, hq]
      exact (eq_intCast (algebraMap ℤ (IntLoc n)) q).symm
    have ha_eq : sigmaVal n a = q := hinj hsig
    refine ⟨-a.val, ?_⟩
    rw [← ha_eq]
    simp [sigmaVal]
  · rintro ⟨t, ht⟩
    refine ⟨⟨-t⟩, ?_⟩
    apply (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).injective
    change sigmaVal n (intToIntLocHom n ⟨-t⟩) = sigmaVal n p
    rw [hq]
    have hsig : sigmaVal n (⟨-t⟩ : NEll n ℤ) = q := by
      simp only [sigmaVal, mul_neg, sub_neg_eq_add]
      linarith
    have h1 : sigmaVal n (intToIntLocHom n ⟨-t⟩) =
        algebraMap ℤ (IntLoc n) (sigmaVal n (⟨-t⟩ : NEll n ℤ)) := by
      change 1 - ((n + 1 : ℕ) : IntLoc n) * (algebraMap ℤ (IntLoc n) (-t)) =
        algebraMap ℤ (IntLoc n) (1 - ((n + 1 : ℕ) : ℤ) * (-t))
      simp only [map_sub, map_one, map_mul, map_natCast, map_neg]
    rw [h1, hsig, eq_intCast]

/-- Equivalence between Dirichlet's theorem for `1 + (n + 1)ℤ` and the statement that infinitely
many `∘ₙ`-primes in `NEll n ℤ[1/(n+1)]` with positive prime norm lie in `NEll n ℤ`. -/
theorem dirichlet_one_iff_infinite_integral_primes_intLoc (n : ℕ) [Fact (2 ≤ n)] :
    Set.Infinite { q : ℕ | q.Prime ∧ q ≡ 1 [MOD (n + 1)] } ↔
      Set.Infinite { p : NEll n (IntLoc n) |
        IsNaryPrime n p ∧ p ∈ Set.range (intToIntLocHom n) ∧
          ∃ q : ℕ, q.Prime ∧ sigmaVal n p = (q : IntLoc n) } := by
  have hinj := algebraMap_intLoc_injective n
  let f : ℕ → NEll n (IntLoc n) :=
    fun q ↦ (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).symm (q : IntLoc n)
  let T : Set ℕ := { q : ℕ | q.Prime ∧ q ≡ 1 [MOD (n + 1)] }
  let S : Set (NEll n (IntLoc n)) :=
    { p | IsNaryPrime n p ∧ p ∈ Set.range (intToIntLocHom n) ∧
      ∃ q : ℕ, q.Prime ∧ sigmaVal n p = (q : IntLoc n) }
  constructor
  · intro hinf
    refine Set.Infinite.image (f := f) ?_ hinf |>.mono ?_
    · intro q₁ _ q₂ _ heq
      have hsig : (q₁ : IntLoc n) = (q₂ : IntLoc n) := by
        have := congrArg (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)) heq
        simpa [f] using this
      have hsig' : algebraMap ℤ (IntLoc n) (q₁ : ℤ) = algebraMap ℤ (IntLoc n) (q₂ : ℤ) := by
        simpa [map_natCast] using hsig
      exact_mod_cast hinj hsig'
    · rintro _ ⟨q, ⟨hq_p, hq_mod⟩, rfl⟩
      have hdvd : ((n + 1 : ℕ) : ℤ) ∣ (q : ℤ) - 1 := by
        rw [← Int.modEq_iff_dvd]
        exact (Int.natCast_modEq_iff.mpr hq_mod).symm
      have hndvd : ¬ q ∣ n + 1 := by
        intro hqn
        have hq_int : (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hqn
        have hq1 : (q : ℤ) ∣ 1 := by
          have : (1 : ℤ) = (q : ℤ) - ((q : ℤ) - 1) := by ring
          rw [this]
          exact dvd_sub dvd_rfl (dvd_trans hq_int hdvd)
        exact hq_p.not_dvd_one (by exact_mod_cast hq1)
      have hsig : sigmaVal n (f q) = (q : IntLoc n) :=
        sigmaVal_sigmaNormEquiv_symm (isUnit_intLoc n) (q : IntLoc n)
      refine ⟨prime_intLoc_of_nat_prime n hq_p hndvd, ?_, q, hq_p, hsig⟩
      exact (mem_range_intToIntLocHom_iff n _ hsig).mpr hdvd
  · intro hinf
    have hsub : S ⊆ f '' T := by
      rintro p ⟨_, hp_rng, q, hq_p, hq_sig⟩
      have hq_int : sigmaVal n p = ((q : ℤ) : IntLoc n) := by simpa using hq_sig
      have hdvd : ((n + 1 : ℕ) : ℤ) ∣ (q : ℤ) - 1 :=
        (mem_range_intToIntLocHom_iff n p hq_int).mp hp_rng
      have hq_mod : q ≡ 1 [MOD (n + 1)] := by
        rw [← Int.natCast_modEq_iff]
        exact (Int.modEq_iff_dvd.mpr hdvd).symm
      refine ⟨q, ⟨hq_p, hq_mod⟩, ?_⟩
      apply (sigmaNormEquiv n (IntLoc n) (isUnit_intLoc n)).injective
      change sigmaVal n (f q) = sigmaVal n p
      rw [hq_sig]
      exact sigmaVal_sigmaNormEquiv_symm (isUnit_intLoc n) (q : IntLoc n)
    by_contra hnot
    have hfin_T : T.Finite := Set.not_infinite.mp hnot
    exact hinf ((hfin_T.image f).subset hsub)

/-- The absorbing zero element `zeroElem n (IntLoc n) (isUnit_intLoc n)` is `∘ₙ`-prime in
`NEll n ℤ[1/(n+1)]`, yet not `∘ₙ`-irreducible (showing the necessity of `sigmaVal n p ≠ 0`
in `isNaryIrreducible_iff_isNaryPrime_intLoc`). -/
theorem isNaryPrime_zeroElem_intLoc (n : ℕ) [Fact (2 ≤ n)] :
    IsNaryPrime n (zeroElem n (IntLoc n) (isUnit_intLoc n)) ∧
      ¬ IsNaryIrreducible n (zeroElem n (IntLoc n) (isUnit_intLoc n)) := by
  let z := zeroElem n (IntLoc n) (isUnit_intLoc n)
  have hz_sig : sigmaVal n z = 0 := sigmaVal_zeroElem n (IntLoc n) (isUnit_intLoc n)
  refine ⟨?_, ?_⟩
  · rw [isNaryPrime_iff_sigmaVal, hz_sig]
    refine ⟨not_isUnit_zero, fun s t _ _ hst ↦ ?_⟩
    rcases mul_eq_zero.mp (zero_dvd_iff.mp hst) with rfl | rfl
    · exact Or.inl dvd_rfl
    · exact Or.inr dvd_rfl
  · intro hirr
    have hz_abs : IsAbsorbing n z := (isZeroElement_zeroElem n (IntLoc n) (isUnit_intLoc n)).1
    rcases hirr.2 z z (hz_abs z).symm with hzu | hzu
    · exact zeroElem_not_isCircUnit (isUnit_intLoc n) hzu
    · exact zeroElem_not_isCircUnit (isUnit_intLoc n) hzu

/-- An integral element `a : NEll n ℤ` maps to a `∘ₙ`-prime in `NEll n ℤ[1/(n+1)]` iff `a` is
already `∘ₙ`-prime in `NEll n ℤ` (since `Σₙ(a)` is coprime to `n + 1`). -/
theorem isNaryPrime_intToIntLocHom_iff (n : ℕ) [Fact (2 ≤ n)] (a : NEll n ℤ) :
    IsNaryPrime n (intToIntLocHom n a) ↔ IsNaryPrime n a := by
  have ha0 : sigmaVal n (intToIntLocHom n a) ≠ 0 := by
    have hsig : sigmaVal n (intToIntLocHom n a) = algebraMap ℤ (IntLoc n) (sigmaVal n a) := by
      change 1 - ((n + 1 : ℕ) : IntLoc n) * (algebraMap ℤ (IntLoc n) a.val) =
        algebraMap ℤ (IntLoc n) (1 - ((n + 1 : ℕ) : ℤ) * a.val)
      simp [map_sub, map_one, map_mul]
    rw [hsig]
    intro h0
    exact IntArithmetic.sigmaVal_ne_zero_int a
      (algebraMap_intLoc_injective n (h0.trans (map_zero _).symm))
  have hsig_eq : sigmaVal n (intToIntLocHom n a) = algebraMap ℤ (IntLoc n) (sigmaVal n a) := by
    change 1 - ((n + 1 : ℕ) : IntLoc n) * (algebraMap ℤ (IntLoc n) a.val) =
      algebraMap ℤ (IntLoc n) (1 - ((n + 1 : ℕ) : ℤ) * a.val)
    simp [map_sub, map_one, map_mul]
  constructor
  · intro hp
    obtain ⟨q, hq_prime, hq_ndvd, hassoc⟩ :=
      (isNaryIrreducible_iff_isNaryPrime_iff_associated_prime_intLoc n
        (intToIntLocHom n a) ha0).2.mp hp
    rw [hsig_eq] at hassoc
    have hq_cast : (q : IntLoc n) = algebraMap ℤ (IntLoc n) (q : ℤ) := by simp
    have hdvd_1 : (q : IntLoc n) ∣ algebraMap ℤ (IntLoc n) (sigmaVal n a) :=
      hassoc.symm.dvd
    have hdvd_2 : algebraMap ℤ (IntLoc n) (sigmaVal n a) ∣ (q : IntLoc n) :=
      hassoc.dvd
    have hq_dvd_a : (q : ℤ) ∣ sigmaVal n a := by
      rcases hdvd_1 with ⟨y, hy⟩
      obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hys⟩ :=
        IsLocalization.surj (Submonoid.powers ((n + 1 : ℕ) : ℤ)) y
      have hmul : algebraMap ℤ (IntLoc n) (sigmaVal n a * ((n + 1 : ℕ) : ℤ) ^ k) =
          algebraMap ℤ (IntLoc n) ((q : ℤ) * s) := by
        calc
          algebraMap ℤ (IntLoc n) (sigmaVal n a * ((n + 1 : ℕ) : ℤ) ^ k)
            = algebraMap ℤ (IntLoc n) (sigmaVal n a) *
                algebraMap ℤ (IntLoc n) (((n + 1 : ℕ) : ℤ) ^ k) := by rw [map_mul]
          _ = ((q : IntLoc n) * y) * algebraMap ℤ (IntLoc n) (((n + 1 : ℕ) : ℤ) ^ k) := by
                rw [hy]
          _ = (q : IntLoc n) * (y * algebraMap ℤ (IntLoc n) (((n + 1 : ℕ) : ℤ) ^ k)) := by
                rw [mul_assoc]
          _ = (q : IntLoc n) * algebraMap ℤ (IntLoc n) s := by rw [hys]
          _ = algebraMap ℤ (IntLoc n) ((q : ℤ) * s) := by rw [hq_cast, map_mul]
      have hmul_z : sigmaVal n a * ((n + 1 : ℕ) : ℤ) ^ k = (q : ℤ) * s :=
        algebraMap_intLoc_injective n hmul
      have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
      have hndvd_pow : ¬ (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) ^ k := by
        intro hdvd
        have hdvd1 : (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := hqz.dvd_of_dvd_pow hdvd
        exact hq_ndvd (by exact_mod_cast hdvd1)
      have hqdvd : (q : ℤ) ∣ sigmaVal n a * ((n + 1 : ℕ) : ℤ) ^ k := ⟨s, hmul_z⟩
      exact (hqz.dvd_or_dvd hqdvd).resolve_right hndvd_pow
    rcases hq_dvd_a with ⟨t, ht⟩
    have ht_dvd_pow : ∃ j : ℕ, t ∣ ((n + 1 : ℕ) : ℤ) ^ j := by
      rcases hdvd_2 with ⟨z, hz⟩
      obtain ⟨⟨r, ⟨_, j, rfl⟩⟩, hzr⟩ :=
        IsLocalization.surj (Submonoid.powers ((n + 1 : ℕ) : ℤ)) z
      have hmul : algebraMap ℤ (IntLoc n) ((q : ℤ) * ((n + 1 : ℕ) : ℤ) ^ j) =
          algebraMap ℤ (IntLoc n) (sigmaVal n a * r) := by
        calc
          algebraMap ℤ (IntLoc n) ((q : ℤ) * ((n + 1 : ℕ) : ℤ) ^ j)
            = (q : IntLoc n) * algebraMap ℤ (IntLoc n) (((n + 1 : ℕ) : ℤ) ^ j) := by
                rw [map_mul, hq_cast]
          _ = (algebraMap ℤ (IntLoc n) (sigmaVal n a) * z) *
                algebraMap ℤ (IntLoc n) (((n + 1 : ℕ) : ℤ) ^ j) := by rw [hz]
          _ = algebraMap ℤ (IntLoc n) (sigmaVal n a) *
                (z * algebraMap ℤ (IntLoc n) (((n + 1 : ℕ) : ℤ) ^ j)) := by rw [mul_assoc]
          _ = algebraMap ℤ (IntLoc n) (sigmaVal n a) * algebraMap ℤ (IntLoc n) r := by
                rw [hzr]
          _ = algebraMap ℤ (IntLoc n) (sigmaVal n a * r) := by rw [map_mul]
      have hmul_z : (q : ℤ) * ((n + 1 : ℕ) : ℤ) ^ j = (q : ℤ) * (t * r) := by
        have h1 := algebraMap_intLoc_injective n hmul
        rw [ht, mul_assoc] at h1
        exact h1
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
      refine ⟨j, ⟨r, mul_left_cancel₀ hq0 hmul_z⟩⟩
    rcases ht_dvd_pow with ⟨j, ht_dvd⟩
    have hcop_t : IsCoprime t (((n + 1 : ℕ) : ℤ) ^ j) :=
      ((isCoprime_sigmaVal_natCast n a).pow_right).of_isCoprime_of_dvd_left
        ⟨q, by rw [ht, mul_comm]⟩
    have hu_t : IsUnit t := hcop_t.isUnit_of_dvd' dvd_rfl ht_dvd
    rw [IntArithmetic.isNaryPrime_int_iff, ht, Int.natAbs_mul, Int.natAbs_natCast,
      Int.isUnit_iff_natAbs_eq.mp hu_t, mul_one]
    exact hq_prime
  · intro ha_prime
    rw [IntArithmetic.isNaryPrime_int_iff] at ha_prime
    let q : ℕ := (sigmaVal n a).natAbs
    have hq_ndvd : ¬ q ∣ n + 1 := by
      intro hdvd
      have hcop := isCoprime_sigmaVal_natCast n a
      have hqdvd : (q : ℤ) ∣ sigmaVal n a := Int.natAbs_dvd.mpr dvd_rfl
      have hqnp1 : (q : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hdvd
      have hcop_q := (hcop.of_isCoprime_of_dvd_left hqdvd).of_isCoprime_of_dvd_right hqnp1
      exact ha_prime.not_isUnit (by exact_mod_cast hcop_q.isUnit_of_dvd' dvd_rfl dvd_rfl)
    have hprime_q : Prime (q : IntLoc n) := prime_intCast_intLoc ha_prime hq_ndvd
    have hassoc : Associated (sigmaVal n (intToIntLocHom n a)) (q : IntLoc n) := by
      rw [hsig_eq]
      rcases Int.natAbs_eq (sigmaVal n a) with h | h
      · have h' : (q : ℤ) = sigmaVal n a := h.symm
        rw [← h']
        simp
      · refine ⟨(-1 : (IntLoc n)ˣ), ?_⟩
        have h' : (q : ℤ) = -(sigmaVal n a) := by linarith
        have hq_eq : (q : IntLoc n) = -algebraMap ℤ (IntLoc n) (sigmaVal n a) := by
          calc
            (q : IntLoc n) = algebraMap ℤ (IntLoc n) (q : ℤ) := by simp
            _ = algebraMap ℤ (IntLoc n) (-(sigmaVal n a)) := by rw [h']
            _ = -algebraMap ℤ (IntLoc n) (sigmaVal n a) := map_neg _ _
        rw [hq_eq]
        simp
    exact isNaryPrime_of_prime_sigmaVal ((hassoc.prime_iff).mpr hprime_q)

/-- Equivalence between Dirichlet's theorem for `±1 + (n + 1)ℤ` and the statement that
infinitely many `∘ₙ`-primes in `NEll n ℤ[1/(n+1)]` lie in the image of `NEll n ℤ`. -/
theorem dirichlet_pm_one_iff_infinite_integral_primes_intLoc (n : ℕ) [Fact (2 ≤ n)] :
    Set.Infinite { q : ℕ | q.Prime ∧ (q ≡ 1 [MOD (n + 1)] ∨ q ≡ n [MOD (n + 1)]) } ↔
      Set.Infinite { p : NEll n (IntLoc n) |
        IsNaryPrime n p ∧ p ∈ Set.range (intToIntLocHom n) } := by
  rw [← IntArithmetic.infinite_isNaryPrime_iff_dirichlet_pm_one n]
  have himg : { p : NEll n (IntLoc n) | IsNaryPrime n p ∧ p ∈ Set.range (intToIntLocHom n) } =
      intToIntLocHom n '' { a : NEll n ℤ | IsNaryPrime n a } := by
    ext p
    constructor
    · rintro ⟨hp, a, rfl⟩
      exact ⟨a, (isNaryPrime_intToIntLocHom_iff n a).mp hp, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(isNaryPrime_intToIntLocHom_iff n a).mpr ha, a, rfl⟩
  rw [himg]
  exact ⟨fun h ↦ h.image (fun _ _ _ _ hxy ↦ intToIntLocHom_injective n hxy),
    fun h ↦ h.of_image (intToIntLocHom n)⟩

end InvertibleCase

end Papers.arxiv_2605_16974
