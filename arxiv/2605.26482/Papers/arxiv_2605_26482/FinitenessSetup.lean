module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2605_26482.Defs
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.Order.Northcott.Enumeration
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Prime ordering, consecutive norm ratios, tail Euler products, and finiteness threshold

This module formalizes the foundational Section 2 infrastructure of Sophie Zhu's paper
*Connected components of the ranges of twisted divisor functions on number fields* in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2605_26482.primeOrder`: norm-nondecreasing enumeration
  `ℕ+ ≃ HeightOneSpectrum (𝓞 K)` of the nonzero prime ideals of `𝓞 K`, with rational values
  `primeOrder_rat_absNorm`, `primeOrder_rat_absNorm_one`, and `primeOrder_rat_absNorm_two`.
* `Papers.arxiv_2605_26482.badPrimeIndices`: indices `S_m` of prime ideals whose norm is not
  coprime to `m`, proved finite for `m ≠ 0` and empty for `m = 1`.
* `Papers.arxiv_2605_26482.coprimeFromIdeals`: nonzero integral ideals `\mathcal{N}_j` not
  divisible by the first `j` prime ideals.
* `Papers.arxiv_2605_26482.adj_ideal` and
  `Papers.arxiv_2605_26482.tendsto_nextChiOneNorm_div_chiOneNorm`: Chebotarev-density proof that
  consecutive norm ratios of primes with `\chi(N(\mathfrak{p})) = 1` tend to `1`.
* `Papers.arxiv_2605_26482.tailZeta` and `Papers.arxiv_2605_26482.coprimeTailZeta`:
  tail Euler products `\zeta_{K,i}(r)` and `\zeta_{K,i,m}(r)` with convergence and recurrence
  identities.
* `Papers.arxiv_2605_26482.exists_finite_coprimeTailZeta_lt` and
  `Papers.arxiv_2605_26482.finitenessThreshold`: finiteness of exceptional indices and
  construction of `j_{K,\chi}(r)`.

## Source correspondence

* Section 2 (`arXiv:2605.26482`, Lemma 2.1, Definition 2.2, Lemma 2.3, and Definition 2.4;
  cf. `[S17, Lemma 2.2]`): `adj_ideal_hasNaturalDensity`, `adj_ideal_infinite`, `adj_ideal`,
  `tailZeta`, `coprimeTailZeta`, `leastGoodPrimeIndex`, `maxGoodNormBelow`, `nextChiOneNorm`,
  `exists_finite_coprimeTailZeta_lt`, and `finitenessThreshold`.
-/

public section

open Filter Topology IsDedekindDomain
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Prime ideal ordering, bad primes, and ideals coprime to initial primes -/

private theorem infinite_heightOneSpectrum (K : Type*) [Field K] [NumberField K] :
    Infinite (HeightOneSpectrum (𝓞 K)) := by
  have hZ : Infinite (HeightOneSpectrum ℤ) := by
    have : Infinite Nat.Primes := Nat.infinite_setOfPred_prime.to_subtype
    refine Infinite.of_injective (fun p : Nat.Primes ↦
      ⟨Ideal.span {(p.1 : ℤ)},
        (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr p.2.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp p.2),
        Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)⟩) ?_
    intro p q hpq
    have hsp : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} :=
      congrArg HeightOneSpectrum.asIdeal hpq
    have hd1 : (p.1 : ℤ) ∣ (q.1 : ℤ) := Ideal.span_singleton_le_span_singleton.mp hsp.ge
    have hd2 : (q.1 : ℤ) ∣ (p.1 : ℤ) := Ideal.span_singleton_le_span_singleton.mp hsp.le
    exact Subtype.ext (Nat.dvd_antisymm (Int.ofNat_dvd.mp hd1) (Int.ofNat_dvd.mp hd2))
  exact Infinite.of_surjective (HeightOneSpectrum.under ℤ)
    (HeightOneSpectrum.under_surjective ℤ (𝓞 K))

private theorem finite_setOf_absNorm_le (K : Type*) [Field K] [NumberField K] (a : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ a}.Finite := by
  refine (TauCeti.primesLE K a).finite_toSet.subset fun v hv ↦ ?_
  rw [Finset.mem_coe, TauCeti.mem_normLE]
  exact_mod_cast hv

private noncomputable def primeOrderData (K : Type*) [Field K] [NumberField K] :
    {e : ℕ ≃ HeightOneSpectrum (𝓞 K) // Monotone (fun n ↦ Ideal.absNorm (e n).asIdeal)} := by
  have := infinite_heightOneSpectrum K
  have h := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) (finite_setOf_absNorm_le K)
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Norm-nondecreasing enumeration of all height-one prime ideals of `𝓞 K` indexed by `ℕ+`. -/
noncomputable def primeOrder (K : Type*) [Field K] [NumberField K] :
    ℕ+ ≃ HeightOneSpectrum (𝓞 K) :=
  Equiv.pnatEquivNat.trans (primeOrderData K).1

theorem primeOrder_monotone (K : Type*) [Field K] [NumberField K] :
    Monotone (fun i : ℕ+ ↦ Ideal.absNorm (primeOrder K i).asIdeal) := by
  intro i j hij
  rw [primeOrder]
  exact (primeOrderData K).2 (Nat.sub_le_sub_right hij 1)

theorem two_le_absNorm_primeOrder (K : Type*) [Field K] [NumberField K] (i : ℕ+) :
    2 ≤ Ideal.absNorm (primeOrder K i).asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm (primeOrder K i)

theorem one_lt_absNorm_primeOrder_real (K : Type*) [Field K] [NumberField K] (i : ℕ+) :
    (1 : ℝ) < Ideal.absNorm (primeOrder K i).asIdeal := by
  exact_mod_cast two_le_absNorm_primeOrder K i

theorem two_le_absNorm_primeOrder_real (K : Type*) [Field K] [NumberField K] (i : ℕ+) :
    (2 : ℝ) ≤ Ideal.absNorm (primeOrder K i).asIdeal :=
  TauCeti.two_le_absNorm_asIdeal_real (primeOrder K i)

theorem tendsto_absNorm_primeOrder_atTop (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun i : ℕ+ ↦ Ideal.absNorm (primeOrder K i).asIdeal) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ ↦ Ideal.absNorm ((primeOrderData K).1 n).asIdeal)
      atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le (finite_setOf_absNorm_le K)
      (primeOrderData K).1.injective
  have hsub : Tendsto (fun i : ℕ+ ↦ (i : ℕ) - 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨⟨b + 1, Nat.succ_pos b⟩, fun i hi ↦ Nat.le_sub_of_add_le hi⟩
  refine (hnat.comp hsub).congr fun i ↦ ?_
  rw [primeOrder]
  rfl

private theorem strictMono_eq_nth_of_range {f : ℕ → ℕ} {p : ℕ → Prop}
    (hf : StrictMono f) (hp : (Set.ofPred p).Infinite) (hrange : Set.range f = Set.ofPred p) :
    f = Nat.nth p := by
  have hnth := Nat.nth_strictMono hp
  have hnth_range := Nat.range_nth_of_infinite hp
  refine funext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk⟩ : Nat.nth p n ∈ Set.range f := by
          rw [hrange, ← hnth_range]; exact Set.mem_range_self n
        by_contra hlt
        have h1 : Nat.nth p n < f n := not_le.mp hlt
        have hkn : k < n := hf.lt_iff_lt.mp (hk.symm ▸ h1)
        exact hkn.ne (hnth.injective ((ih k hkn).symm.trans hk))
      · obtain ⟨k, hk⟩ : f n ∈ Set.range (Nat.nth p) := by
          rw [hnth_range, ← hrange]; exact Set.mem_range_self n
        by_contra hlt
        have h1 : f n < Nat.nth p n := not_le.mp hlt
        have hkn : k < n := hnth.lt_iff_lt.mp (hk.symm ▸ h1)
        exact hkn.ne (hf.injective ((ih k hkn).trans hk))

theorem primeOrder_rat_absNorm (k : ℕ+) :
    Ideal.absNorm (primeOrder ℚ k).asIdeal = Nat.nth Nat.Prime ((k : ℕ) - 1) := by
  let g : ℕ → ℕ := fun n ↦ Ideal.absNorm ((primeOrderData ℚ).1 n).asIdeal
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at hab
    exact (primeOrderData ℚ).1.injective
      (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab))
  have hg_range : Set.range g = Set.ofPred Nat.Prime := by
    ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq, g]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rw [← hn, Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator _
    · obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      obtain ⟨n, rfl⟩ := (primeOrderData ℚ).1.surjective v
      exact ⟨n, hv⟩
  have hfun := strictMono_eq_nth_of_range ((primeOrderData ℚ).2.strictMono_of_injective hg_inj)
    Nat.infinite_setOfPred_prime hg_range
  rw [primeOrder, Equiv.trans_apply]
  exact congrFun hfun ((k : ℕ) - 1)

theorem primeOrder_rat_absNorm_one :
    Ideal.absNorm (primeOrder ℚ 1).asIdeal = 2 := by
  rw [primeOrder_rat_absNorm, PNat.val_ofNat, Nat.sub_self, Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le Nat.prime_two) (le_csInf ⟨2, Nat.prime_two⟩ fun p hp ↦ hp.two_le)

theorem primeOrder_rat_absNorm_two :
    Ideal.absNorm (primeOrder ℚ 2).asIdeal = 3 := by
  rw [primeOrder_rat_absNorm, PNat.val_ofNat]
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [Nat.nth_zero]
    exact le_antisymm (Nat.sInf_le Nat.prime_two) (le_csInf ⟨2, Nat.prime_two⟩ fun p hp ↦ hp.two_le)
  have hleast : IsLeast {x | x.Prime ∧ ∀ k < 1, Nat.nth Nat.Prime k < x} 3 := by
    refine ⟨⟨Nat.prime_three, fun k hk ↦ ?_⟩, fun x hx ↦ ?_⟩
    · have hk0 : k = 0 := by omega
      rw [hk0, h0]
      omega
    · have h2 := hx.2 0 Nat.one_pos
      rw [h0] at h2
      omega
  exact (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime 1).unique hleast

theorem primeOrder_rat_strictMono :
    StrictMono (fun k : ℕ+ ↦ Ideal.absNorm (primeOrder ℚ k).asIdeal) := by
  intro i j hij
  dsimp only
  rw [primeOrder_rat_absNorm, primeOrder_rat_absNorm]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.sub_lt_sub_right i.pos hij)

/-- Indices of prime ideals of `𝓞 K` whose norm is not coprime to `m`. -/
def badPrimeIndices (K : Type*) [Field K] [NumberField K] (m : ℕ) : Set ℕ+ :=
  {i : ℕ+ | ¬ Nat.Coprime (Ideal.absNorm (primeOrder K i).asIdeal) m}

@[simp]
theorem mem_badPrimeIndices_iff {K : Type*} [Field K] [NumberField K] {m : ℕ} {i : ℕ+} :
    i ∈ badPrimeIndices K m ↔ ¬ Nat.Coprime (Ideal.absNorm (primeOrder K i).asIdeal) m :=
  Iff.rfl

private theorem not_coprime_absNorm_iff_natCast_mem {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    ¬ Nat.Coprime (Ideal.absNorm 𝔭.asIdeal) m ↔ (m : 𝓞 K) ∈ 𝔭.asIdeal := by
  constructor
  · intro hnc
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    have hlt1 : 1 < Nat.gcd (Ideal.absNorm 𝔭.asIdeal) m := by
      rw [Nat.Coprime] at hnc
      have hpos : 0 < Nat.gcd (Ideal.absNorm 𝔭.asIdeal) m :=
        Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm0)
      omega
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hlt1.ne'
    have hmax : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    obtain ⟨p, _, _, hpP, hp, hpow⟩ := Ideal.exists_prime_and_absNorm_eq_pow 𝔭.asIdeal
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (hpow ▸ hqdvd.trans (Nat.gcd_dvd_left _ _)))
    subst hqp
    rcases hqdvd.trans (Nat.gcd_dvd_right _ _) with ⟨k, rfl⟩
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpP
  · intro hmem hcop
    have hdvd : Ideal.absNorm 𝔭.asIdeal ∣ m ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast (S := 𝓞 K) m]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hgcd := (hcop.pow_right (Module.finrank ℤ (𝓞 K))).gcd_eq_one
    rw [Nat.gcd_eq_left hdvd] at hgcd
    have hlt := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
    omega

theorem badPrimeIndices_finite (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : m ≠ 0) :
    (badPrimeIndices K m).Finite := by
  have hm_ne : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm
  refine ((Ideal.finite_factors hm_ne).preimage (primeOrder K).injective.injOn).subset
    fun i hi ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  exact (not_coprime_absNorm_iff_natCast_mem (primeOrder K i) m).mp hi

@[simp]
theorem badPrimeIndices_one (K : Type*) [Field K] [NumberField K] :
    badPrimeIndices K 1 = ∅ := by
  ext i; simp

theorem coprime_of_chi_ne_zero {m : ℕ} {χ : DirichletCharacter ℂ m}
    {n : ℕ} (hχ : χ n ≠ 0) : Nat.Coprime n m := by
  have hunit : IsUnit ((n : ℕ) : ZMod m) := by
    by_contra hnu
    exact hχ (χ.map_nonunit hnu)
  exact (ZMod.isUnit_iff_coprime n m).mp hunit

theorem notMem_badPrimeIndices_of_chi_ne_zero {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} {i : ℕ+}
    (hχ : χ (Ideal.absNorm (primeOrder K i).asIdeal) ≠ 0) :
    i ∉ badPrimeIndices K m := by
  rw [mem_badPrimeIndices_iff, not_not]
  exact coprime_of_chi_ne_zero hχ

/-- The set `\mathcal{N}_j` of nonzero integral ideals of `𝓞 K` not divisible by any of the
first `j` prime ideals in the norm ordering. -/
def coprimeFromIdeals (K : Type*) [Field K] [NumberField K] (j : ℕ) : Set ((Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ | ∀ i : ℕ+, (i : ℕ) ≤ j → ¬ (primeOrder K i).asIdeal ∣ (I : Ideal (𝓞 K))}

@[simp]
theorem mem_coprimeFromIdeals_iff {K : Type*} [Field K] [NumberField K] {j : ℕ}
    {I : (Ideal (𝓞 K))⁰} :
    I ∈ coprimeFromIdeals K j ↔
      ∀ i : ℕ+, (i : ℕ) ≤ j → ¬ (primeOrder K i).asIdeal ∣ (I : Ideal (𝓞 K)) :=
  Iff.rfl

@[simp]
theorem coprimeFromIdeals_zero (K : Type*) [Field K] [NumberField K] :
    coprimeFromIdeals K 0 = Set.univ := by
  ext I
  simp only [mem_coprimeFromIdeals_iff, Set.mem_univ, iff_true]
  exact fun i hi ↦ absurd hi (Nat.not_le_of_lt i.pos)

theorem coprimeFromIdeals_antitone (K : Type*) [Field K] [NumberField K] :
    Antitone (coprimeFromIdeals K) :=
  fun _ _ hle _ hI i hi ↦ hI i (hi.trans hle)

theorem isCoprime_primeIdealPow_of_not_dvd {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {J : (Ideal (𝓞 K))⁰} (hJ : ¬ 𝔭.asIdeal ∣ (J : Ideal (𝓞 K)))
    (a : ℕ) :
    IsCoprime ((𝔭.primeIdealPow a : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) (J : Ideal (𝓞 K)) := by
  rw [HeightOneSpectrum.coe_primeIdealPow]
  refine IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  by_contra hne
  have heq := 𝔭.isMaximal.eq_of_le hne le_sup_left
  exact hJ (Ideal.dvd_iff_le.mpr (le_sup_right.trans heq.symm.le))

theorem primeIdealPow_mul_mem_coprimeFromIdeals_pred {K : Type*} [Field K] [NumberField K]
    (j : ℕ+) (a : ℕ) {J : (Ideal (𝓞 K))⁰} (hJ : J ∈ coprimeFromIdeals K (j : ℕ)) :
    (primeOrder K j).primeIdealPow a * J ∈ coprimeFromIdeals K ((j : ℕ) - 1) := by
  rw [mem_coprimeFromIdeals_iff]
  intro i hi hdvd
  rw [Submonoid.coe_mul, HeightOneSpectrum.coe_primeIdealPow] at hdvd
  rcases (primeOrder K i).prime.dvd_mul.mp hdvd with hpow | hJ_dvd
  · have hpi := (primeOrder K i).prime.dvd_of_dvd_pow hpow
    have heq : primeOrder K j = primeOrder K i := HeightOneSpectrum.asIdeal_injective
      ((primeOrder K j).isMaximal.eq_of_le (primeOrder K i).isPrime.ne_top
        (Ideal.dvd_iff_le.mp hpi))
    have hij := (primeOrder K).injective heq
    have : (i : ℕ) < (j : ℕ) := by have := j.pos; omega
    exact this.ne (congrArg PNat.val hij.symm)
  · exact hJ i (by omega) hJ_dvd

theorem exists_primeIdealPow_mul_coprimeFromIdeals {K : Type*} [Field K] [NumberField K]
    (j : ℕ+) {I : (Ideal (𝓞 K))⁰} (hI : I ∈ coprimeFromIdeals K ((j : ℕ) - 1)) :
    ∃ (a : ℕ) (J : (Ideal (𝓞 K))⁰),
      J ∈ coprimeFromIdeals K (j : ℕ) ∧ I = (primeOrder K j).primeIdealPow a * J := by
  have : (primeOrder K j).asIdeal.IsMaximal := (primeOrder K j).isMaximal
  obtain ⟨Q, hsup, hIeq⟩ := Ideal.eq_prime_pow_mul_coprime
    (mem_nonZeroDivisors_iff_ne_zero.mp I.2) (primeOrder K j).asIdeal
  have hQne : Q ≠ ⊥ := by
    intro hQ
    rw [hQ, Ideal.mul_bot] at hIeq
    exact mem_nonZeroDivisors_iff_ne_zero.mp I.2 hIeq
  let J : (Ideal (𝓞 K))⁰ := ⟨Q, mem_nonZeroDivisors_of_ne_zero hQne⟩
  have hJ_cop : ¬ (primeOrder K j).asIdeal ∣ (J : Ideal (𝓞 K)) := fun hdvd ↦
    (primeOrder K j).isMaximal.ne_top (by rwa [sup_eq_left.mpr (Ideal.dvd_iff_le.mp hdvd)] at hsup)
  refine ⟨Multiset.count (primeOrder K j).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))), J, ?_, Subtype.ext ?_⟩
  · rw [mem_coprimeFromIdeals_iff]
    intro i hi hdvd
    rcases eq_or_lt_of_le hi with heq | _
    · exact (PNat.coe_injective heq ▸ hJ_cop) hdvd
    · refine hI i (by omega) ?_
      rw [hIeq]
      exact hdvd.mul_left _
  · rw [Submonoid.coe_mul, HeightOneSpectrum.coe_primeIdealPow]
    exact hIeq

/-! ### Density and consecutive norm ratio of primes with `\chi(N(\mathfrak{p})) = 1` -/

/-- Prime ideals `𝔭` of `𝓞 K` satisfying `\chi(N(\mathfrak{p})) = 1`. -/
def chiOnePrimes (K : Type*) [Field K] [NumberField K] {m : ℕ}
    (χ : DirichletCharacter ℂ m) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 : HeightOneSpectrum (𝓞 K) | χ (Ideal.absNorm 𝔭.asIdeal) = 1}

@[simp]
theorem mem_chiOnePrimes_iff {K : Type*} [Field K] [NumberField K] {m : ℕ}
    {χ : DirichletCharacter ℂ m} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ chiOnePrimes K χ ↔ χ (Ideal.absNorm 𝔭.asIdeal) = 1 :=
  Iff.rfl

/-- For `0 < m` and `χ : DirichletCharacter ℂ m`, the set of prime ideals of `𝓞 K` with
`χ(N(𝔭)) = 1` has strictly positive natural density. -/
theorem adj_ideal_hasNaturalDensity (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    ∃ δ : ℝ, 0 < δ ∧ NumberField.Set.HasNaturalDensity (chiOnePrimes K χ) δ := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let L := CyclotomicField m K
  have : IsGalois K L := IsCyclotomicExtension.isGalois {m} K L
  let ζ : L := IsCyclotomicExtension.zeta m K L
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m K L
  let T : Finset (ConjClasses (L ≃ₐ[K] L)) :=
    Finset.univ.filter fun C ↦ ∃ σ ∈ C.carrier, χ ((hζ.autToPow K σ : (ZMod m)ˣ) : ZMod m) = 1
  have hconj_eq : ∀ {σ τ : L ≃ₐ[K] L}, IsConj σ τ →
      hζ.autToPow K σ = hζ.autToPow K τ := by
    intro σ τ hst
    rw [isConj_iff] at hst
    obtain ⟨c, hc⟩ := hst
    rw [← hc, map_mul, map_mul, map_inv, mul_comm (hζ.autToPow K c), mul_inv_cancel_right]
  have hT_all : ∀ {C : ConjClasses (L ≃ₐ[K] L)}, C ∈ T →
      ∀ σ ∈ C.carrier, χ ((hζ.autToPow K σ : (ZMod m)ˣ) : ZMod m) = 1 := by
    intro C hC σ hσ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨τ, hτ, hτ1⟩ := hC
    have hst : IsConj τ σ := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj,
        ConjClasses.mem_carrier_iff_mk_eq.mp hτ, ConjClasses.mem_carrier_iff_mk_eq.mp hσ]
    rwa [← hconj_eq hst]
  have h1T : (1 : ConjClasses (L ≃ₐ[K] L)) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, by rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.one_eq_mk_one], by simp⟩
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    ⋃ C ∈ T, NumberField.Chebotarev.frobeniusPrimeSet K L C
  have hS_dens : NumberField.Set.HasNaturalDensity S
      (∑ C ∈ T, (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) :=
    NumberField.Set.hasNaturalDensity_biUnion_finset
      (fun C _ ↦ NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet K L C)
      (fun _ _ _ _ hne ↦ NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)
  have hsymm : (symmDiff (chiOnePrimes K χ) S).Finite := by
    have hm_ne : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hm.ne'
    refine (Ideal.finite_factors hm_ne).subset fun 𝔭 h𝔭 ↦ ?_
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    by_contra hm_nmem
    have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q :=
      fun Q _ _ ↦ IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem L m hm_nmem Q
    have hram : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K L := by
      rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not]
      exact hur
    obtain ⟨C, hC, _⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hram
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hpow_eq := (NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_autToPow_eq_absNorm hζ σ
      hm_nmem).mp hC
    have hiff : 𝔭 ∈ chiOnePrimes K χ ↔ 𝔭 ∈ S := by
      constructor
      · intro h𝔭1
        refine Set.mem_iUnion₂.mpr ⟨ConjClasses.mk σ, ?_, hC⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨σ, ConjClasses.mem_carrier_mk, by rw [hpow_eq]; exact h𝔭1⟩
      · intro h𝔭S
        obtain ⟨D, hDT, h𝔭D⟩ := Set.mem_iUnion₂.mp h𝔭S
        have hDeq : D = ConjClasses.mk σ := by
          by_contra hne
          exact Set.disjoint_left.mp
            (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) h𝔭D hC
        subst hDeq
        rw [mem_chiOnePrimes_iff, ← hpow_eq]
        exact hT_all hDT σ ConjClasses.mem_carrier_mk
    rcases h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h2 (hiff.mpr h1)
  refine ⟨∑ C ∈ T, (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L), ?_,
    hS_dens.of_finite_symmDiff hsymm⟩
  have hC1 : 0 < Nat.card (1 : ConjClasses (L ≃ₐ[K] L)).carrier := ConjClasses.card_carrier_pos _
  have hG : 0 < Nat.card (L ≃ₐ[K] L) := Nat.card_pos
  exact lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun C : ConjClasses (L ≃ₐ[K] L) ↦
      (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) (fun _ _ ↦ by positivity) h1T)

/-- For `0 < m` and `χ : DirichletCharacter ℂ m`, infinitely many prime ideals of `𝓞 K`
satisfy `χ(N(𝔭)) = 1`. -/
theorem adj_ideal_infinite (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    (chiOnePrimes K χ).Infinite := by
  obtain ⟨δ, hδ, hdens⟩ := adj_ideal_hasNaturalDensity K hm χ
  exact hdens.infinite hδ.ne'

private theorem primeCount_chiOnePrimes_eq_of_lt_succ {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (e : ℕ+ ≃ chiOnePrimes K χ)
    (he : Monotone (fun i : ℕ+ ↦ Ideal.absNorm (e i).1.asIdeal))
    {i : ℕ+} {x : ℝ} (hlo : (Ideal.absNorm (e i).1.asIdeal : ℝ) ≤ x)
    (hhi : x < Ideal.absNorm (e (i + 1)).1.asIdeal) :
    TauCeti.primeCount K (chiOnePrimes K χ) x = (i : ℕ) := by
  classical
  rw [TauCeti.primeCount_eq_card]
  have hbij : ((TauCeti.primesLE K x).filter (· ∈ chiOnePrimes K χ)).card =
      (Finset.Icc 1 (i : ℕ)).card := by
    refine Finset.card_bij (fun 𝔭 h𝔭 ↦ ((e.symm ⟨𝔭, (Finset.mem_filter.mp h𝔭).2⟩ : ℕ+) : ℕ))
      ?_ ?_ ?_
    · intro 𝔭 h𝔭
      rw [Finset.mem_filter, TauCeti.mem_normLE] at h𝔭
      rw [Finset.mem_Icc]
      refine ⟨(e.symm ⟨𝔭, h𝔭.2⟩).pos, ?_⟩
      by_contra hgt
      have hle : i + 1 ≤ e.symm ⟨𝔭, h𝔭.2⟩ := Nat.succ_le_of_lt (not_le.mp hgt)
      have hnorm : (Ideal.absNorm (e (i + 1)).1.asIdeal : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by
        exact_mod_cast (by simpa only [Equiv.apply_symm_apply] using he hle)
      linarith
    · intro 𝔭₁ h𝔭₁ 𝔭₂ h𝔭₂ heq
      exact congrArg Subtype.val (e.symm.injective (PNat.coe_injective heq))
    · intro k hk
      rw [Finset.mem_Icc] at hk
      let kp : ℕ+ := ⟨k, hk.1⟩
      refine ⟨(e kp).1, ?_, ?_⟩
      · rw [Finset.mem_filter, TauCeti.mem_normLE]
        exact ⟨(show (Ideal.absNorm (e kp).1.asIdeal : ℝ) ≤ Ideal.absNorm (e i).1.asIdeal by
          exact_mod_cast he (show kp ≤ i from hk.2)).trans hlo, (e kp).2⟩
      · have hsub : (⟨(e kp).1, (e kp).2⟩ : chiOnePrimes K χ) = e kp := rfl
        rw [hsub, Equiv.symm_apply_apply]
        rfl
  rw [hbij, Nat.card_Icc]
  simp only [add_tsub_cancel_right]

private theorem tendsto_absNorm_chiOne_atTop {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (e : ℕ+ ≃ chiOnePrimes K χ) :
    Tendsto (fun i : ℕ+ ↦ Ideal.absNorm (e i).1.asIdeal) atTop atTop := by
  have hfin : ∀ a : ℕ, {p : chiOnePrimes K χ | Ideal.absNorm p.1.asIdeal ≤ a}.Finite :=
    fun a ↦ (finite_setOf_absNorm_le K a).preimage Subtype.coe_injective.injOn
  have h0 := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin
    (e.injective.comp Equiv.pnatEquivNat.symm.injective)
  have hsub : Tendsto (fun i : ℕ+ ↦ (i : ℕ) - 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨⟨b + 1, Nat.succ_pos b⟩, fun i hi ↦ Nat.le_sub_of_add_le hi⟩
  refine (h0.comp hsub).congr fun i ↦ ?_
  have heq : Equiv.pnatEquivNat.symm ((i : ℕ) - 1) = i :=
    PNat.coe_injective (by simp; have := i.pos; omega)
  simp only [Function.comp_apply, heq]

/-- Given `0 < m`, `χ : DirichletCharacter ℂ m`, and a norm-monotone bijection `e` onto
prime ideals with `χ(N(𝔭)) = 1`, consecutive prime norms satisfy `N(e (i + 1)) / N(e i) → 1`. -/
theorem adj_ideal (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (e : ℕ+ ≃ chiOnePrimes K χ)
    (he : Monotone (fun i : ℕ+ ↦ Ideal.absNorm (e i).1.asIdeal)) :
    Tendsto (fun i : ℕ+ ↦
      (Ideal.absNorm (e (i + 1)).1.asIdeal : ℝ) / Ideal.absNorm (e i).1.asIdeal)
      atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hdens⟩ := adj_ideal_hasNaturalDensity K hm χ
  have hpit := NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp hdens
  by_contra hnot
  have hge1 : ∀ i : ℕ+, 1 ≤
      (Ideal.absNorm (e (i + 1)).1.asIdeal : ℝ) / Ideal.absNorm (e i).1.asIdeal := fun i ↦
    (one_le_div (TauCeti.absNorm_asIdeal_real_pos _)).mpr
      (by exact_mod_cast he (show i ≤ i + 1 from Nat.le_succ i))
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη, hfreq⟩ := hnot
  have hstep : ∀ n : ℕ, ∃ i : ℕ+, n.succPNat ≤ i ∧
      1 + η ≤ (Ideal.absNorm (e (i + 1)).1.asIdeal : ℝ) / Ideal.absNorm (e i).1.asIdeal := by
    intro n
    obtain ⟨i, hi, hdist⟩ := hfreq n.succPNat
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge1 i))] at hdist
    exact ⟨i, hi, by linarith⟩
  choose seq hseq_ge hseq_jump using hstep
  have hseq_top : Tendsto seq atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦
      (show (b : ℕ) ≤ (n.succPNat : ℕ) from hn.trans (Nat.le_succ n)).trans (hseq_ge n)⟩
  let xseq : ℕ → ℝ := fun n ↦ (Ideal.absNorm (e (seq n)).1.asIdeal : ℝ)
  let yseq : ℕ → ℝ := fun n ↦ (1 + η / 2) * xseq n
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_absNorm_chiOne_atTop e).comp hseq_top)
  have hy_top : Tendsto yseq atTop atTop := Tendsto.const_mul_atTop (by linarith) hx_top
  have hy_lt_succ : ∀ n : ℕ, yseq n < Ideal.absNorm (e (seq n + 1)).1.asIdeal := fun n ↦ by
    have hxn_pos : 0 < xseq n := TauCeti.absNorm_asIdeal_real_pos _
    have hj := hseq_jump n
    rw [le_div_iff₀ hxn_pos] at hj
    exact (mul_lt_mul_of_pos_right (by linarith) hxn_pos).trans_le hj
  have hcount_eq : ∀ n : ℕ,
      TauCeti.primeCount K (chiOnePrimes K χ) (yseq n) =
        TauCeti.primeCount K (chiOnePrimes K χ) (xseq n) := fun n ↦ by
    have hxn_pos : 0 < xseq n := TauCeti.absNorm_asIdeal_real_pos _
    have h1 := primeCount_chiOnePrimes_eq_of_lt_succ e he le_rfl
      ((lt_mul_of_one_lt_left hxn_pos (by linarith)).trans (hy_lt_succ n))
    have h2 := primeCount_chiOnePrimes_eq_of_lt_succ e he
      (le_mul_of_one_le_left hxn_pos.le (by linarith)) (hy_lt_succ n)
    exact h2.trans h1.symm
  have hdiv_lim : Tendsto (fun n : ℕ ↦
      (TauCeti.primeCount K (chiOnePrimes K χ) (yseq n) / (yseq n / Real.log (yseq n))) /
      (TauCeti.primeCount K (chiOnePrimes K χ) (xseq n) / (xseq n / Real.log (xseq n))))
      atTop (𝓝 1) := by
    have h := (hpit.comp hy_top).div (hpit.comp hx_top) hδ.ne'
    rw [div_self hδ.ne'] at h
    exact h
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (yseq n) / Real.log (xseq n)) atTop (𝓝 1) := by
    have h1 : ∀ᶠ n in atTop,
        Real.log (1 + η / 2) / Real.log (xseq n) + 1 = Real.log (yseq n) / Real.log (xseq n) := by
      filter_upwards [hx_top.eventually_gt_atTop 1] with n hn
      have hlogx : Real.log (xseq n) ≠ 0 := (Real.log_pos hn).ne'
      rw [show yseq n = (1 + η / 2) * xseq n from rfl,
        Real.log_mul (by linarith) (by linarith), add_div, div_self hlogx]
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 + η / 2) / Real.log (xseq n) + 1)
        atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hx_top)).add tendsto_const_nhds
    rw [zero_add] at h2
    exact h2.congr' h1
  have hother : Tendsto (fun n : ℕ ↦
      (TauCeti.primeCount K (chiOnePrimes K χ) (yseq n) / (yseq n / Real.log (yseq n))) /
      (TauCeti.primeCount K (chiOnePrimes K χ) (xseq n) / (xseq n / Real.log (xseq n))))
      atTop (𝓝 ((1 + η / 2)⁻¹ * 1)) := by
    refine (tendsto_const_nhds.mul hlog_ratio).congr' ?_
    filter_upwards [hx_top.eventually_gt_atTop 1, hy_top.eventually_gt_atTop 1] with n hx1 hy1
    have hcnt : TauCeti.primeCount K (chiOnePrimes K χ) (xseq n) ≠ 0 := by
      have hxn_pos : 0 < xseq n := TauCeti.absNorm_asIdeal_real_pos _
      rw [primeCount_chiOnePrimes_eq_of_lt_succ e he le_rfl
        ((lt_mul_of_one_lt_left hxn_pos (by linarith)).trans (hy_lt_succ n))]
      exact Nat.cast_ne_zero.mpr (seq n).ne_zero
    have hx0 : xseq n ≠ 0 := by linarith
    have hlogx : Real.log (xseq n) ≠ 0 := (Real.log_pos hx1).ne'
    have hlogy : Real.log (yseq n) ≠ 0 := (Real.log_pos hy1).ne'
    rw [hcount_eq n]
    simp only [yseq]
    field_simp [hcnt, hx0, hlogx, hlogy]
  have heq := tendsto_nhds_unique hdiv_lim hother
  rw [mul_one] at heq
  linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < 1 + η / 2)]

/-! ### Tail Euler products -/

/-- Tail Euler product `\zeta_{K,i}(r) = \prod_{k > i} (1 - N(\mathfrak{p}_k)^{-r})^{-1}`. -/
noncomputable def tailZeta (K : Type*) [Field K] [NumberField K] (i : ℕ) (r : ℝ) : ℝ :=
  ∏' k : {k : ℕ+ // i < (k : ℕ)},
    (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹

theorem tailZeta_def (K : Type*) [Field K] [NumberField K] (i : ℕ) (r : ℝ) :
    tailZeta K i r = ∏' k : {k : ℕ+ // i < (k : ℕ)},
      (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹ := by
  rw [tailZeta]

/-- Coprime tail Euler product `\zeta_{K,i,m}(r)` over `k > i` with `k ∉ S_m`. -/
noncomputable def coprimeTailZeta (K : Type*) [Field K] [NumberField K]
    (i m : ℕ) (r : ℝ) : ℝ :=
  ∏' k : {k : ℕ+ // i < (k : ℕ) ∧ k ∉ badPrimeIndices K m},
    (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹

theorem coprimeTailZeta_def (K : Type*) [Field K] [NumberField K] (i m : ℕ) (r : ℝ) :
    coprimeTailZeta K i m r =
      ∏' k : {k : ℕ+ // i < (k : ℕ) ∧ k ∉ badPrimeIndices K m},
        (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹ := by
  rw [coprimeTailZeta]

theorem summable_absNorm_primeOrder_rpow (K : Type*) [Field K] [NumberField K] {r : ℝ}
    (hr : 1 < r) :
    Summable fun k : ℕ+ ↦ (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r) :=
  (TauCeti.summable_absNorm_rpow_primes_of_one_lt hr).comp_injective (primeOrder K).injective

theorem absNorm_primeOrder_rpow_lt_one (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 0 < r) (k : ℕ+) :
    (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (one_lt_absNorm_primeOrder_real K k) (neg_lt_zero.mpr hr)

theorem summable_log_one_sub_absNorm_rpow (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) :
    Summable fun k : ℕ+ ↦
      Real.log (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r)) :=
  (Real.summable_log_one_add_of_summable (summable_absNorm_primeOrder_rpow K hr).neg).congr
    fun _ ↦ congrArg Real.log (sub_eq_add_neg _ _).symm

theorem summable_log_inv_one_sub_absNorm_rpow (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) :
    Summable fun k : ℕ+ ↦
      Real.log ((1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹) :=
  (summable_log_one_sub_absNorm_rpow K hr).neg.congr fun _ ↦ (Real.log_inv _).symm

theorem multipliable_one_sub_absNorm_rpow (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) :
    Multipliable fun k : ℕ+ ↦ 1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r) :=
  Real.multipliable_of_summable_log
    (fun k ↦ sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k))
    (summable_log_one_sub_absNorm_rpow K hr)

theorem multipliable_inv_one_sub_absNorm_rpow (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) :
    Multipliable fun k : ℕ+ ↦ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹ :=
  Real.multipliable_of_summable_log
    (fun k ↦ inv_pos.mpr (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k)))
    (summable_log_inv_one_sub_absNorm_rpow K hr)

private theorem multipliable_subtype_of_pos_summable_log {ι : Type*} {f : ι → ℝ}
    (hfpos : ∀ i, 0 < f i) (hflog : Summable fun i ↦ Real.log (f i)) (S : Set ι) :
    Multipliable fun k : S ↦ f k.1 :=
  Real.multipliable_of_summable_log (fun k ↦ hfpos k.1) (hflog.subtype (· ∈ S))

theorem tprod_inv_of_pos_summable_log {ι : Type*} {f : ι → ℝ}
    (hfpos : ∀ i, 0 < f i) (hflog : Summable fun i ↦ Real.log (f i)) :
    ∏' i, (f i)⁻¹ = (∏' i, f i)⁻¹ := by
  have hinv_log : Summable fun i ↦ Real.log ((f i)⁻¹) :=
    hflog.neg.congr fun i ↦ (Real.log_inv _).symm
  rw [← Real.rexp_tsum_eq_tprod hfpos hflog,
    ← Real.rexp_tsum_eq_tprod (fun i ↦ inv_pos.mpr (hfpos i)) hinv_log, ← Real.exp_neg]
  congr 1
  rw [← tsum_neg]
  exact tsum_congr fun i ↦ Real.log_inv (f i)

theorem tprod_union_of_disjoint_of_pos_summable_log {ι : Type*} {f : ι → ℝ}
    (hfpos : ∀ i, 0 < f i) (hflog : Summable fun i ↦ Real.log (f i))
    {s₁ s₂ : Set ι} (hdisj : Disjoint s₁ s₂) :
    ∏' k : (s₁ ∪ s₂ : Set ι), f k.1 = (∏' k : s₁, f k.1) * ∏' k : s₂, f k.1 := by
  rw [← Real.rexp_tsum_eq_tprod (f := fun k : ↑(s₁ ∪ s₂) ↦ f k.1) (fun k ↦ hfpos k.1)
      (hflog.subtype _),
    ← Real.rexp_tsum_eq_tprod (f := fun k : s₁ ↦ f k.1) (fun k ↦ hfpos k.1) (hflog.subtype _),
    ← Real.rexp_tsum_eq_tprod (f := fun k : s₂ ↦ f k.1) (fun k ↦ hfpos k.1) (hflog.subtype _),
    ← Real.exp_add]
  congr 1
  exact (hflog.subtype (· ∈ s₁)).tsum_union_of_disjoint hdisj (hflog.subtype (· ∈ s₂))

theorem tailZeta_eq_coprimeTailZeta_one (K : Type*) [Field K] [NumberField K]
    (i : ℕ) (r : ℝ) :
    tailZeta K i r = coprimeTailZeta K i 1 r := by
  rw [tailZeta_def, coprimeTailZeta_def]
  exact tprod_congr_subtype
    (fun k : ℕ+ ↦ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹)
    fun k ↦ by rw [badPrimeIndices_one]; simp

theorem one_le_tprod_real {ι : Type*} {f : ι → ℝ} (hf1 : ∀ i, 1 ≤ f i) :
    1 ≤ ∏' i, f i := by
  by_cases hf : Multipliable f
  · exact ge_of_tendsto hf.hasProd
      (Eventually.of_forall fun s ↦ Finset.one_le_prod₀ fun i _ ↦ hf1 i)
  · rw [tprod_eq_one_of_not_multipliable hf]

theorem tprod_le_one_real {ι : Type*} {f : ι → ℝ} (hf01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∏' i, f i ≤ 1 := by
  by_cases hf : Multipliable f
  · exact le_of_tendsto hf.hasProd (Eventually.of_forall fun s ↦
      Finset.prod_le_one₀ (fun i _ ↦ (hf01 i).1) (fun i _ ↦ (hf01 i).2))
  · rw [tprod_eq_one_of_not_multipliable hf]

theorem one_le_coprimeTailZeta {K : Type*} [Field K] [NumberField K] (i m : ℕ)
    {r : ℝ} (hr : 1 < r) :
    1 ≤ coprimeTailZeta K i m r := by
  rw [coprimeTailZeta_def]
  refine one_le_tprod_real fun k ↦ ?_
  have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k.1
  have hnn : (0 : ℝ) ≤ (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r) := by positivity
  exact one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩

theorem one_lt_coprimeTailZeta {K : Type*} [Field K] [NumberField K] (i : ℕ)
    {m : ℕ} (hm : m ≠ 0) {r : ℝ} (hr : 1 < r) :
    1 < coprimeTailZeta K i m r := by
  have hmult : Multipliable fun k : {k : ℕ+ // i < (k : ℕ) ∧ k ∉ badPrimeIndices K m} ↦
      (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹ :=
    multipliable_subtype_of_pos_summable_log
      (fun k ↦ inv_pos.mpr
        (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k)))
      (summable_log_inv_one_sub_absNorm_rpow K hr)
      {k : ℕ+ | i < (k : ℕ) ∧ k ∉ badPrimeIndices K m}
  have hfin : ({k : ℕ+ | (k : ℕ) ≤ i} ∪ badPrimeIndices K m).Finite :=
    ((Set.finite_Iic i).preimage PNat.coe_injective.injOn).union (badPrimeIndices_finite K hm)
  obtain ⟨k₀, hk₀⟩ := (Set.Infinite.sdiff Set.infinite_univ hfin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le,
    true_and] at hk₀
  let ksub : {k : ℕ+ // i < (k : ℕ) ∧ k ∉ badPrimeIndices K m} := ⟨k₀, hk₀⟩
  have hle : (1 - (Ideal.absNorm (primeOrder K k₀).asIdeal : ℝ) ^ (-r))⁻¹ ≤
      coprimeTailZeta K i m r := by
    rw [coprimeTailZeta_def]
    have hprod := hmult.prod_le_tprod_of_nonneg (s := {ksub})
      (fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr
        (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) j.1).le))
      fun j _ ↦ by
        have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) j.1
        have hnn : (0 : ℝ) ≤ (Ideal.absNorm (primeOrder K j.1).asIdeal : ℝ) ^ (-r) := by positivity
        exact one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩
    simpa only [Finset.prod_singleton, ksub] using hprod
  have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k₀
  have hpos : 0 < (Ideal.absNorm (primeOrder K k₀).asIdeal : ℝ) ^ (-r) :=
    Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  exact ((one_lt_inv₀ (by linarith)).mpr (by linarith)).trans_le hle

theorem hasProd_subtype_nat_add (f : ℕ+ → ℝ) (hfpos : ∀ k, 0 < f k)
    (hflog : Summable fun k ↦ Real.log (f k)) (S : Set ℕ+) (i : ℕ) :
    HasProd (fun n : ℕ ↦ S.mulIndicator f (n + i).succPNat)
      (∏' k : {k : ℕ+ // i < (k : ℕ) ∧ k ∈ S}, f k.1) := by
  classical
  let T : Set ℕ+ := {k : ℕ+ | i < (k : ℕ) ∧ k ∈ S}
  let gLog : ℕ → ℝ := fun n ↦ if (n + i).succPNat ∈ S then Real.log (f (n + i).succPNat) else 0
  have hinj : Function.Injective (fun n : ℕ ↦ (n + i).succPNat) := fun a b h ↦ by
    have := congrArg PNat.val h
    simp only [Nat.succPNat, PNat.mk_coe] at this
    omega
  have hgLog_sum : Summable gLog :=
    (hflog.comp_injective hinj).norm.of_norm_bounded fun n ↦ by
      dsimp only [gLog]
      split_ifs
      · exact le_rfl
      · simp
  let U : Set ℕ := {n : ℕ | (n + i).succPNat ∈ S}
  have hsupp : Function.support gLog ⊆ U := fun n hn ↦ by
    by_contra hnot
    exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  let eqv : U ≃ T :=
    { toFun := fun n ↦ ⟨(n.1 + i).succPNat, by change i < (n.1 + i + 1); omega, n.2⟩
      invFun := fun k ↦ ⟨(k.1 : ℕ) - (i + 1), by
        have hk : i < (k.1 : ℕ) := k.2.1
        have hkeq : ((k.1 : ℕ) - (i + 1) + i).succPNat = k.1 :=
          PNat.coe_injective (by simp only [Nat.succPNat, PNat.mk_coe]; omega)
        change ((k.1 : ℕ) - (i + 1) + i).succPNat ∈ S
        rw [hkeq]
        exact k.2.2⟩
      left_inv := fun n ↦ Subtype.ext (by simp only [Nat.succPNat, PNat.mk_coe]; omega)
      right_inv := fun k ↦ Subtype.ext (PNat.coe_injective (by
        have hk : i < (k.1 : ℕ) := k.2.1
        simp only [Nat.succPNat, PNat.mk_coe]; omega)) }
  have htsum_eq : ∑' n : ℕ, gLog n = ∑' k : T, Real.log (f k.1) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have heq1 : (∑' n : U, gLog n.1) = ∑' n : U, Real.log (f (eqv n).1) :=
      tsum_congr fun n ↦ ite_eq_left_iff.mpr fun h ↦ absurd n.2 h
    rw [heq1]
    exact eqv.tsum_eq (fun k : T ↦ Real.log (f k.1))
  have hprod : HasProd (fun n : ℕ ↦ S.mulIndicator f (n + i).succPNat)
      (Real.exp (∑' n : ℕ, gLog n)) := by
    refine Real.hasProd_of_hasSum_log (fun n ↦ ?_) ?_
    · rw [Set.mulIndicator_apply]
      split_ifs <;> [exact hfpos _; exact zero_lt_one]
    · have hlog_eq : (fun n : ℕ ↦ Real.log (S.mulIndicator f (n + i).succPNat)) = gLog := by
        ext n
        rw [Set.mulIndicator_apply]
        dsimp only [gLog]
        split_ifs <;> simp [Real.log_one]
      rw [hlog_eq]
      exact hgLog_sum.hasSum
  have hrexp := Real.rexp_tsum_eq_tprod (f := fun k : T ↦ f k.1)
    (fun k ↦ hfpos k.1) (hflog.subtype (· ∈ T))
  rw [htsum_eq, hrexp] at hprod
  exact hprod

private noncomputable def natCoprimeInvFactor (K : Type*) [Field K] [NumberField K]
    (m : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  (badPrimeIndices K m)ᶜ.mulIndicator
    (fun k ↦ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹) n.succPNat

private theorem natCoprimeInvFactor_pos (K : Type*) [Field K] [NumberField K]
    (m : ℕ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < natCoprimeInvFactor K m r n := by
  classical
  rw [natCoprimeInvFactor, Set.mulIndicator_apply]
  split_ifs
  · exact inv_pos.mpr (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K hr n.succPNat))
  · exact zero_lt_one

private theorem summable_log_natCoprimeInvFactor (K : Type*) [Field K] [NumberField K]
    (m : ℕ) {r : ℝ} (hr : 1 < r) :
    Summable fun n : ℕ ↦ Real.log (natCoprimeInvFactor K m r n) := by
  classical
  have hinj : Function.Injective (fun n : ℕ ↦ n.succPNat) := fun a b h ↦ by
    have := congrArg PNat.val h
    simp only [Nat.succPNat, PNat.mk_coe] at this
    omega
  refine ((summable_log_inv_one_sub_absNorm_rpow K hr).comp_injective hinj).norm.of_norm_bounded
    fun n ↦ ?_
  rw [natCoprimeInvFactor, Set.mulIndicator_apply]
  split_ifs <;> simp [Real.log_one]

private theorem coprimeTailZeta_eq_tprod_nat (K : Type*) [Field K] [NumberField K]
    (i m : ℕ) {r : ℝ} (hr : 1 < r) :
    coprimeTailZeta K i m r = ∏' n : ℕ, natCoprimeInvFactor K m r (n + i) := by
  rw [coprimeTailZeta_def]
  have hhas : HasProd (fun n : ℕ ↦ natCoprimeInvFactor K m r (n + i))
      (∏' k : {k : ℕ+ // i < (k : ℕ) ∧ k ∈ (badPrimeIndices K m)ᶜ},
        (1 - (Ideal.absNorm (primeOrder K k.1).asIdeal : ℝ) ^ (-r))⁻¹) :=
    hasProd_subtype_nat_add
      (fun k ↦ (1 - (Ideal.absNorm (primeOrder K k).asIdeal : ℝ) ^ (-r))⁻¹)
      (fun k ↦ inv_pos.mpr
        (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) k)))
      (summable_log_inv_one_sub_absNorm_rpow K hr) (badPrimeIndices K m)ᶜ i
  exact hhas.tprod_eq.symm

theorem tendsto_coprimeTailZeta_atTop_one (K : Type*) [Field K] [NumberField K]
    (m : ℕ) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun i : ℕ ↦ coprimeTailZeta K i m r) atTop (𝓝 1) := by
  have hsum : Tendsto (fun i : ℕ ↦ ∑' n : ℕ, Real.log (natCoprimeInvFactor K m r (n + i)))
      atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n ↦ Real.log (natCoprimeInvFactor K m r n))
  have hexp := (Real.continuous_exp.tendsto 0).comp hsum
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun i ↦ ?_
  rw [coprimeTailZeta_eq_tprod_nat K i m hr]
  exact Real.rexp_tsum_eq_tprod (fun n ↦ natCoprimeInvFactor_pos K m (zero_lt_one.trans hr) _)
    ((summable_log_natCoprimeInvFactor K m hr).comp_injective (add_left_injective i))

private theorem coprimeTailZeta_succ_eq (K : Type*) [Field K] [NumberField K]
    (i m : ℕ) {r : ℝ} (hr : 1 < r) :
    coprimeTailZeta K i m r =
      natCoprimeInvFactor K m r i * coprimeTailZeta K (i + 1) m r := by
  have hr0 := zero_lt_one.trans hr
  have hsum_i := (summable_log_natCoprimeInvFactor K m hr).comp_injective (add_left_injective i)
  have hsum_i1 :=
    (summable_log_natCoprimeInvFactor K m hr).comp_injective (add_left_injective (i + 1))
  rw [coprimeTailZeta_eq_tprod_nat K i m hr, coprimeTailZeta_eq_tprod_nat K (i + 1) m hr,
    ← Real.rexp_tsum_eq_tprod (fun n ↦ natCoprimeInvFactor_pos K m hr0 _) hsum_i,
    ← Real.rexp_tsum_eq_tprod (fun n ↦ natCoprimeInvFactor_pos K m hr0 _) hsum_i1]
  have hsplit : ∑' n : ℕ, Real.log (natCoprimeInvFactor K m r (n + i)) =
      Real.log (natCoprimeInvFactor K m r i) +
        ∑' n : ℕ, Real.log (natCoprimeInvFactor K m r (n + (i + 1))) := by
    have h := hsum_i.tsum_eq_zero_add
    simpa only [Function.comp_apply, zero_add, add_assoc, add_comm 1 i] using h
  rw [hsplit, Real.exp_add, Real.exp_log (natCoprimeInvFactor_pos K m hr0 i)]

theorem coprimeTailZeta_succ_of_notMem {K : Type*} [Field K] [NumberField K]
    {i m : ℕ} (hi : i.succPNat ∉ badPrimeIndices K m) {r : ℝ} (hr : 1 < r) :
    coprimeTailZeta K i m r =
      (1 - (Ideal.absNorm (primeOrder K i.succPNat).asIdeal : ℝ) ^ (-r))⁻¹ *
        coprimeTailZeta K (i + 1) m r := by
  rw [coprimeTailZeta_succ_eq K i m hr, natCoprimeInvFactor, Set.mulIndicator_of_mem hi]

theorem coprimeTailZeta_succ_of_mem {K : Type*} [Field K] [NumberField K]
    {i m : ℕ} (hi : i.succPNat ∈ badPrimeIndices K m) {r : ℝ} (hr : 1 < r) :
    coprimeTailZeta K i m r = coprimeTailZeta K (i + 1) m r := by
  rw [coprimeTailZeta_succ_eq K i m hr, natCoprimeInvFactor,
    Set.mulIndicator_of_notMem (not_not.mpr hi), one_mul]

theorem coprimeTailZeta_antitone (K : Type*) [Field K] [NumberField K]
    (m : ℕ) {r : ℝ} (hr : 1 < r) :
    Antitone (fun i : ℕ ↦ coprimeTailZeta K i m r) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  by_cases hmem : i.succPNat ∈ badPrimeIndices K m
  · rw [coprimeTailZeta_succ_of_mem hmem hr]
  · rw [coprimeTailZeta_succ_of_notMem hmem hr]
    have h1 := one_le_coprimeTailZeta (K := K) (i + 1) m hr
    have hlt := absNorm_primeOrder_rpow_lt_one K (zero_lt_one.trans hr) i.succPNat
    have hnn : (0 : ℝ) ≤ (Ideal.absNorm (primeOrder K i.succPNat).asIdeal : ℝ) ^ (-r) := by
      positivity
    have hge1 : 1 ≤ (1 - (Ideal.absNorm (primeOrder K i.succPNat).asIdeal : ℝ) ^ (-r))⁻¹ :=
      one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩
    exact le_mul_of_one_le_left (by positivity) hge1

/-! ### Least good prime index, `q_j`, `Q_j`, Lemma 2.2, and `j_{K,\chi}(r)` -/

private theorem exists_goodPrimeIndex (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    ∃ n : ℕ, n.succPNat ∉ badPrimeIndices K m ∧
      χ (Ideal.absNorm (primeOrder K n.succPNat).asIdeal) = 1 := by
  obtain ⟨𝔭, h𝔭⟩ := (adj_ideal_infinite K hm χ).nonempty
  let j : ℕ+ := (primeOrder K).symm 𝔭
  have hj_chi : χ (Ideal.absNorm (primeOrder K j).asIdeal) = 1 := by
    simpa only [j, Equiv.apply_symm_apply] using mem_chiOnePrimes_iff.mp h𝔭
  have hj_eq : ((j : ℕ) - 1).succPNat = j := PNat.coe_injective (by simp; have := j.pos; omega)
  refine ⟨(j : ℕ) - 1, ?_, ?_⟩
  · rw [hj_eq]
    exact notMem_badPrimeIndices_of_chi_ne_zero (by rw [hj_chi]; exact one_ne_zero)
  · rwa [hj_eq]

/-- Least index `j_+ ∈ ℕ+ \ S_m` such that `\chi(N(\mathfrak{p}_{j_+})) = 1`. -/
noncomputable def leastGoodPrimeIndex (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) : ℕ+ := by
  classical
  exact if h : ∃ n : ℕ, n.succPNat ∉ badPrimeIndices K m ∧
      χ (Ideal.absNorm (primeOrder K n.succPNat).asIdeal) = 1
    then (Nat.find h).succPNat else 1

theorem leastGoodPrimeIndex_notMem {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    leastGoodPrimeIndex K χ ∉ badPrimeIndices K m := by
  classical
  have hex := exists_goodPrimeIndex K hm χ
  rw [leastGoodPrimeIndex, dite_eq_left hex]
  exact (Nat.find_spec hex).1

theorem leastGoodPrimeIndex_chi_eq_one {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    χ (Ideal.absNorm (primeOrder K (leastGoodPrimeIndex K χ)).asIdeal) = 1 := by
  classical
  have hex := exists_goodPrimeIndex K hm χ
  rw [leastGoodPrimeIndex, dite_eq_left hex]
  exact (Nat.find_spec hex).2

theorem leastGoodPrimeIndex_le {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) {χ : DirichletCharacter ℂ m} {j : ℕ+}
    (hj : χ (Ideal.absNorm (primeOrder K j).asIdeal) = 1) :
    leastGoodPrimeIndex K χ ≤ j := by
  classical
  have hex := exists_goodPrimeIndex K hm χ
  rw [leastGoodPrimeIndex, dite_eq_left hex]
  have hj_eq : ((j : ℕ) - 1).succPNat = j := PNat.coe_injective (by simp; have := j.pos; omega)
  have hmin := Nat.find_min' hex
    ⟨by rw [hj_eq]; exact notMem_badPrimeIndices_of_chi_ne_zero (by rw [hj]; exact one_ne_zero),
      by rwa [hj_eq]⟩
  change Nat.find hex + 1 ≤ (j : ℕ)
  have := j.pos
  omega

theorem leastGoodPrimeIndex_eq_one_of_chi_one {K : Type*} [Field K] [NumberField K] :
    leastGoodPrimeIndex K (1 : DirichletCharacter ℂ 1) = 1 := by
  have h1 : (1 : DirichletCharacter ℂ 1) (Ideal.absNorm (primeOrder K 1).asIdeal) = 1 := by
    simp [Subsingleton.elim ((Ideal.absNorm (primeOrder K 1).asIdeal : ℕ) : ZMod 1) 1]
  exact le_antisymm (leastGoodPrimeIndex_le Nat.one_pos h1) one_le

/-- Maximum norm `N(\mathfrak{q}_j)` among prime ideals `\mathfrak{q}` with
`\chi(N(\mathfrak{q})) = 1` and `N(\mathfrak{q}) ≤ N(\mathfrak{p}_j)`. -/
noncomputable def maxGoodNormBelow (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ+) : ℕ := by
  classical
  exact ((Finset.range (j : ℕ)).filter fun n ↦
    χ (Ideal.absNorm (primeOrder K n.succPNat).asIdeal) = 1).sup
      fun n ↦ Ideal.absNorm (primeOrder K n.succPNat).asIdeal

theorem maxGoodNormBelow_le {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ+) :
    maxGoodNormBelow K χ j ≤ Ideal.absNorm (primeOrder K j).asIdeal := by
  classical
  rw [maxGoodNormBelow, Finset.sup_le_iff]
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  exact primeOrder_monotone K (show n.succPNat ≤ j from hn.1)

theorem le_maxGoodNormBelow_of_chi_eq_one {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} {j : ℕ+}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭1 : χ (Ideal.absNorm 𝔭.asIdeal) = 1)
    (h𝔭le : Ideal.absNorm 𝔭.asIdeal ≤ Ideal.absNorm (primeOrder K j).asIdeal) :
    Ideal.absNorm 𝔭.asIdeal ≤ maxGoodNormBelow K χ j := by
  classical
  let k : ℕ+ := (primeOrder K).symm 𝔭
  have hk_norm : Ideal.absNorm (primeOrder K k).asIdeal = Ideal.absNorm 𝔭.asIdeal := by simp [k]
  have hk_chi : χ (Ideal.absNorm (primeOrder K k).asIdeal) = 1 := by rwa [hk_norm]
  let f : ℕ → ℕ := fun n ↦ Ideal.absNorm (primeOrder K n.succPNat).asIdeal
  by_cases hkj : (k : ℕ) ≤ (j : ℕ)
  · have hkeq : ((k : ℕ) - 1).succPNat = k :=
      PNat.coe_injective (by simp; have := k.pos; omega)
    have hmem : (k : ℕ) - 1 ∈ (Finset.range (j : ℕ)).filter fun n ↦
        χ (Ideal.absNorm (primeOrder K n.succPNat).asIdeal) = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := k.pos; omega), by rwa [hkeq]⟩
    simpa only [maxGoodNormBelow, f, hkeq, hk_norm] using Finset.le_sup (f := f) hmem
  · have hjk : j ≤ k := le_of_not_ge hkj
    have heq : Ideal.absNorm (primeOrder K j).asIdeal = Ideal.absNorm 𝔭.asIdeal :=
      le_antisymm ((primeOrder_monotone K hjk).trans_eq hk_norm) h𝔭le
    have hjeq : ((j : ℕ) - 1).succPNat = j :=
      PNat.coe_injective (by simp; have := j.pos; omega)
    have hmem : (j : ℕ) - 1 ∈ (Finset.range (j : ℕ)).filter fun n ↦
        χ (Ideal.absNorm (primeOrder K n.succPNat).asIdeal) = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := j.pos; omega), by rwa [hjeq, heq]⟩
    simpa only [maxGoodNormBelow, f, hjeq, heq] using Finset.le_sup (f := f) hmem

theorem exists_prime_absNorm_eq_maxGoodNormBelow {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) {χ : DirichletCharacter ℂ m} {j : ℕ+}
    (hj : leastGoodPrimeIndex K χ ≤ j) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      χ (Ideal.absNorm 𝔭.asIdeal) = 1 ∧ Ideal.absNorm 𝔭.asIdeal = maxGoodNormBelow K χ j := by
  classical
  let s := (Finset.range (j : ℕ)).filter fun n ↦
    χ (Ideal.absNorm (primeOrder K n.succPNat).asIdeal) = 1
  let j₀ := leastGoodPrimeIndex K χ
  have hj₀eq : ((j₀ : ℕ) - 1).succPNat = j₀ := PNat.coe_injective (by simp; have := j₀.pos; omega)
  have hs_ne : s.Nonempty := ⟨(j₀ : ℕ) - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := j₀.pos; have : (j₀ : ℕ) ≤ (j : ℕ) := hj; omega),
      by rw [hj₀eq]; exact leastGoodPrimeIndex_chi_eq_one hm χ⟩⟩
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_mem_eq_sup s hs_ne
    fun n ↦ Ideal.absNorm (primeOrder K n.succPNat).asIdeal
  exact ⟨primeOrder K n₀.succPNat, (Finset.mem_filter.mp hn₀).2, hmax.symm⟩

theorem two_le_maxGoodNormBelow {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) {χ : DirichletCharacter ℂ m} {j : ℕ+}
    (hj : leastGoodPrimeIndex K χ ≤ j) :
    2 ≤ maxGoodNormBelow K χ j := by
  obtain ⟨𝔭, _, h𝔭⟩ := exists_prime_absNorm_eq_maxGoodNormBelow hm hj
  rw [← h𝔭]
  exact NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem maxGoodNormBelow_eq_self_of_chi_eq_one {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} {j : ℕ+}
    (hj : χ (Ideal.absNorm (primeOrder K j).asIdeal) = 1) :
    maxGoodNormBelow K χ j = Ideal.absNorm (primeOrder K j).asIdeal :=
  le_antisymm (maxGoodNormBelow_le χ j) (le_maxGoodNormBelow_of_chi_eq_one hj le_rfl)

theorem maxGoodNormBelow_one_eq {K : Type*} [Field K] [NumberField K] (j : ℕ+) :
    maxGoodNormBelow K (1 : DirichletCharacter ℂ 1) j =
      Ideal.absNorm (primeOrder K j).asIdeal :=
  maxGoodNormBelow_eq_self_of_chi_eq_one (by
    simp [Subsingleton.elim ((Ideal.absNorm (primeOrder K j).asIdeal : ℕ) : ZMod 1) 1])

theorem maxGoodNormBelow_succ_of_mem_badPrimeIndices {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) {χ : DirichletCharacter ℂ m} {j : ℕ+}
    (hj : leastGoodPrimeIndex K χ ≤ j) (hbad : j + 1 ∈ badPrimeIndices K m) :
    maxGoodNormBelow K χ (j + 1) = maxGoodNormBelow K χ j := by
  obtain ⟨𝔭, h𝔭1, h𝔭eq⟩ :=
    exists_prime_absNorm_eq_maxGoodNormBelow hm (hj.trans (show j ≤ j + 1 from Nat.le_succ j))
  obtain ⟨𝔮, h𝔮1, h𝔮eq⟩ := exists_prime_absNorm_eq_maxGoodNormBelow hm hj
  have hle1 : maxGoodNormBelow K χ j ≤ maxGoodNormBelow K χ (j + 1) := by
    rw [← h𝔮eq]
    exact le_maxGoodNormBelow_of_chi_eq_one h𝔮1
      (h𝔮eq.symm ▸ (maxGoodNormBelow_le χ j).trans (primeOrder_monotone K (Nat.le_succ j)))
  have hle2 : maxGoodNormBelow K χ (j + 1) ≤ maxGoodNormBelow K χ j := by
    rw [← h𝔭eq]
    have hne : Ideal.absNorm 𝔭.asIdeal ≠ Ideal.absNorm (primeOrder K (j + 1)).asIdeal := by
      intro heq
      have hcop := coprime_of_chi_ne_zero (by rw [← heq]; simp [h𝔭1] :
        χ (Ideal.absNorm (primeOrder K (j + 1)).asIdeal) ≠ 0)
      exact hbad hcop
    let k : ℕ+ := (primeOrder K).symm 𝔭
    have hk_lt : k < j + 1 := by
      by_contra hge
      have hle' := primeOrder_monotone K (not_lt.mp hge)
      simp only [k, Equiv.apply_symm_apply] at hle'
      exact hne (le_antisymm (h𝔭eq.symm ▸ maxGoodNormBelow_le χ (j + 1)) hle')
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp hk_lt
    exact le_maxGoodNormBelow_of_chi_eq_one h𝔭1
      (by simpa only [k, Equiv.apply_symm_apply] using primeOrder_monotone K hk_le)
  exact le_antisymm hle2 hle1

theorem tendsto_maxGoodNormBelow_atTop (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    Tendsto (fun j : ℕ+ ↦ maxGoodNormBelow K χ j) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨𝔭, h𝔭1, h𝔭B⟩ := ((adj_ideal_infinite K hm χ).sdiff (finite_setOf_absNorm_le K B)).nonempty
  simp only [Set.mem_ofPred_eq, not_le] at h𝔭B
  let j₀ : ℕ+ := (primeOrder K).symm 𝔭
  refine eventually_atTop.mpr ⟨j₀, fun j hj ↦ ?_⟩
  have hle : Ideal.absNorm 𝔭.asIdeal ≤ Ideal.absNorm (primeOrder K j).asIdeal := by
    simpa only [j₀, Equiv.apply_symm_apply] using primeOrder_monotone K hj
  exact h𝔭B.le.trans (le_maxGoodNormBelow_of_chi_eq_one (mem_chiOnePrimes_iff.mp h𝔭1) hle)

/-- The least norm `N(\mathfrak{Q}_j)` strictly greater than `N(\mathfrak{q}_j)` of a prime
ideal `\mathfrak{Q}` with `\chi(N(\mathfrak{Q})) = 1`. -/
noncomputable def nextChiOneNorm (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (j : ℕ+) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, maxGoodNormBelow K χ j < N ∧
      ∃ 𝔭 : HeightOneSpectrum (𝓞 K), Ideal.absNorm 𝔭.asIdeal = N ∧ χ N = 1
    then Nat.find h else 1

private theorem exists_nextChiOneNorm (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (j : ℕ+) :
    ∃ N : ℕ, maxGoodNormBelow K χ j < N ∧
      ∃ 𝔭 : HeightOneSpectrum (𝓞 K), Ideal.absNorm 𝔭.asIdeal = N ∧ χ N = 1 := by
  obtain ⟨𝔭, h𝔭⟩ := ((adj_ideal_infinite K hm χ).sdiff
    (finite_setOf_absNorm_le K (maxGoodNormBelow K χ j))).nonempty
  simp only [Set.mem_sdiff, mem_chiOnePrimes_iff, Set.mem_ofPred_eq, not_le] at h𝔭
  exact ⟨Ideal.absNorm 𝔭.asIdeal, h𝔭.2, 𝔭, rfl, h𝔭.1⟩

theorem lt_nextChiOneNorm (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (j : ℕ+) :
    maxGoodNormBelow K χ j < nextChiOneNorm K χ j := by
  classical
  have hex := exists_nextChiOneNorm K hm χ j
  rw [nextChiOneNorm, dite_eq_left hex]
  exact (Nat.find_spec hex).1

theorem nextChiOneNorm_spec (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (j : ℕ+) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      Ideal.absNorm 𝔭.asIdeal = nextChiOneNorm K χ j ∧
        χ (nextChiOneNorm K χ j) = 1 := by
  classical
  have hex := exists_nextChiOneNorm K hm χ j
  rw [nextChiOneNorm, dite_eq_left hex]
  exact (Nat.find_spec hex).2

theorem absNorm_succ_le_nextChiOneNorm {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (j : ℕ+) :
    Ideal.absNorm (primeOrder K (j + 1)).asIdeal ≤ nextChiOneNorm K χ j := by
  obtain ⟨𝔔, h𝔔norm, h𝔔chi⟩ := nextChiOneNorm_spec K hm χ j
  have hlt_q := lt_nextChiOneNorm K hm χ j
  rw [← h𝔔norm] at hlt_q ⊢
  by_contra hnot
  let k : ℕ+ := (primeOrder K).symm 𝔔
  have hk_lt : k < j + 1 := by
    by_contra hge
    have hle := primeOrder_monotone K (not_lt.mp hge)
    simp only [k, Equiv.apply_symm_apply] at hle
    omega
  have hk_le : k ≤ j := Nat.lt_succ_iff.mp hk_lt
  have hle_j : Ideal.absNorm 𝔔.asIdeal ≤ Ideal.absNorm (primeOrder K j).asIdeal := by
    simpa only [k, Equiv.apply_symm_apply] using primeOrder_monotone K hk_le
  have hle_q := le_maxGoodNormBelow_of_chi_eq_one (by rwa [h𝔔norm]) hle_j
  omega

/-- For `0 < m` and `χ : DirichletCharacter ℂ m`, the norm ratio
`nextChiOneNorm K χ j / maxGoodNormBelow K χ j` tends to `1`. -/
theorem tendsto_nextChiOneNorm_div_chiOneNorm (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    Tendsto (fun j : ℕ+ ↦ (nextChiOneNorm K χ j : ℝ) / maxGoodNormBelow K χ j)
      atTop (𝓝 1) := by
  classical
  have : Infinite (chiOnePrimes K χ) := (adj_ideal_infinite K hm χ).to_subtype
  have hfin : ∀ a : ℕ, {p : chiOnePrimes K χ | Ideal.absNorm p.1.asIdeal ≤ a}.Finite :=
    fun a ↦ (finite_setOf_absNorm_le K a).preimage Subtype.coe_injective.injOn
  have hex := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun p : chiOnePrimes K χ ↦ Ideal.absNorm p.1.asIdeal) hfin
  let e : ℕ+ ≃ chiOnePrimes K χ := Equiv.pnatEquivNat.trans (Classical.choose hex)
  have he : Monotone (fun i : ℕ+ ↦ Ideal.absNorm (e i).1.asIdeal) :=
    fun i₁ i₂ hle ↦ (Classical.choose_spec hex) (Nat.sub_le_sub_right hle 1)
  have hadj := adj_ideal K hm χ e he
  let j₀ := leastGoodPrimeIndex K χ
  have hi_exists : ∀ j : ℕ+, j₀ ≤ j →
      ∃ i : ℕ+, Ideal.absNorm (e i).1.asIdeal = maxGoodNormBelow K χ j ∧
        Ideal.absNorm (e (i + 1)).1.asIdeal = nextChiOneNorm K χ j := by
    intro j hj
    obtain ⟨𝔭, h𝔭1, h𝔭eq⟩ := exists_prime_absNorm_eq_maxGoodNormBelow hm hj
    have hs_fin : {k : ℕ+ | Ideal.absNorm (e k).1.asIdeal ≤ maxGoodNormBelow K χ j}.Finite :=
      (hfin (maxGoodNormBelow K χ j)).preimage e.injective.injOn
    have hs_ne : {k : ℕ+ | Ideal.absNorm (e k).1.asIdeal ≤ maxGoodNormBelow K χ j}.Nonempty :=
      ⟨e.symm ⟨𝔭, h𝔭1⟩, by simp [h𝔭eq]⟩
    let s := hs_fin.toFinset
    have hs_fin_ne : s.Nonempty := hs_fin.toFinset_nonempty.mpr hs_ne
    let i := s.max' hs_fin_ne
    have hi_mem : Ideal.absNorm (e i).1.asIdeal ≤ maxGoodNormBelow K χ j :=
      hs_fin.mem_toFinset.mp (Finset.max'_mem s hs_fin_ne)
    have hi_ge : maxGoodNormBelow K χ j ≤ Ideal.absNorm (e i).1.asIdeal := by
      have hk_mem : e.symm ⟨𝔭, h𝔭1⟩ ∈ s := hs_fin.mem_toFinset.mpr (by simp [h𝔭eq])
      exact h𝔭eq.symm.trans_le (by simpa using he (s.le_max' _ hk_mem))
    have hi_eq := le_antisymm hi_mem hi_ge
    have hi1_gt : maxGoodNormBelow K χ j < Ideal.absNorm (e (i + 1)).1.asIdeal := by
      by_contra hle
      have hcontra := s.le_max' (i + 1) (hs_fin.mem_toFinset.mpr (not_lt.mp hle))
      exact (show i < i + 1 from Nat.lt_succ_self i).not_ge hcontra
    obtain ⟨𝔔, h𝔔norm, h𝔔chi⟩ := nextChiOneNorm_spec K hm χ j
    let kq : ℕ+ := e.symm ⟨𝔔, by rwa [mem_chiOnePrimes_iff, h𝔔norm]⟩
    have hkq_gt : i < kq := by
      by_contra hle
      have hle' := he (not_lt.mp hle)
      simp only [kq, Equiv.apply_symm_apply, h𝔔norm] at hle'
      linarith [lt_nextChiOneNorm K hm χ j, hi_eq]
    have hi1_le_Q : Ideal.absNorm (e (i + 1)).1.asIdeal ≤ nextChiOneNorm K χ j := by
      have hle' := he (show i + 1 ≤ kq from hkq_gt)
      simpa only [kq, Equiv.apply_symm_apply, h𝔔norm] using hle'
    have hQ_le_i1 : nextChiOneNorm K χ j ≤ Ideal.absNorm (e (i + 1)).1.asIdeal := by
      have hexN := exists_nextChiOneNorm K hm χ j
      rw [nextChiOneNorm, dite_eq_left hexN]
      exact Nat.find_min' hexN ⟨hi1_gt, (e (i + 1)).1, rfl, (e (i + 1)).2⟩
    exact ⟨i, hi_eq, le_antisymm hi1_le_Q hQ_le_i1⟩
  rw [Metric.tendsto_atTop] at hadj ⊢
  intro ε hε
  obtain ⟨I, hI⟩ := hadj ε hε
  have hmax_top := (tendsto_atTop.mp (tendsto_maxGoodNormBelow_atTop K hm χ))
    (Ideal.absNorm (e I).1.asIdeal + 1)
  rw [eventually_atTop] at hmax_top
  obtain ⟨J₁, hJ₁⟩ := hmax_top
  refine ⟨max j₀ J₁, fun j hj ↦ ?_⟩
  obtain ⟨i, hi_eq, hi1_eq⟩ := hi_exists j ((le_max_left j₀ J₁).trans hj)
  have hi_gt : I ≤ i := by
    by_contra hlt
    have hle := he (not_le.mp hlt).le
    have hj1 := hJ₁ j ((le_max_right j₀ J₁).trans hj)
    change (Ideal.absNorm (e i).1.asIdeal : ℕ) ≤ Ideal.absNorm (e I).1.asIdeal at hle
    omega
  rw [← hi_eq, ← hi1_eq]
  exact hI i hi_gt

/-- For `1 < r`, `0 < m`, and `χ : DirichletCharacter ℂ m`, only finitely many `j ∉ S_m`
with `j_+ ≤ j` satisfy `\zeta_{K,j,m}(r) < 1 + N(\mathfrak{q}_j)^{-r}`. -/
theorem exists_finite_coprimeTailZeta_lt {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    {j : ℕ+ | j ∉ badPrimeIndices K m ∧ leastGoodPrimeIndex K χ ≤ j ∧
      coprimeTailZeta K j m r < 1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r)}.Finite := by
  let j₀ := leastGoodPrimeIndex K χ
  let y : ℕ+ → ℝ := fun j ↦
    coprimeTailZeta K j m r / (1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r))
  have hy_lim : Tendsto y atTop (𝓝 1) := by
    have hpnat : Tendsto (fun j : ℕ+ ↦ (j : ℕ)) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨⟨max b 1, by positivity⟩,
        fun j hj ↦ le_trans (le_max_left _ _) hj⟩
    have hnum := (tendsto_coprimeTailZeta_atTop_one K m hr).comp hpnat
    have hpow := (tendsto_rpow_neg_atTop (zero_lt_one.trans hr)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_maxGoodNormBelow_atTop K hm χ))
    have hden : Tendsto (fun j : ℕ+ ↦ 1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r)) atTop (𝓝 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hpow
      rw [add_zero] at hadd
      exact hadd.congr fun _ ↦ rfl
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp
    ((tendsto_nextChiOneNorm_div_chiOneNorm K hm χ).eventually_lt_const
      (Real.one_lt_rpow one_lt_two (div_pos one_pos (zero_lt_one.trans hr))))
  let Jstar : ℕ+ := max j₀ J₁
  have hy_anti : ∀ j : ℕ+, Jstar ≤ j → y (j + 1) ≤ y j := fun j hj ↦ by
    have hj0 : j₀ ≤ j := (le_max_left j₀ J₁).trans hj
    have hj1 : J₁ ≤ j := (le_max_right j₀ J₁).trans hj
    have hsucc : (j : ℕ).succPNat = j + 1 := rfl
    by_cases hbad : j + 1 ∈ badPrimeIndices K m
    · have hs := coprimeTailZeta_succ_of_mem (K := K) (i := (j : ℕ)) (hsucc ▸ hbad) hr
      have hq := maxGoodNormBelow_succ_of_mem_badPrimeIndices hm hj0 hbad
      dsimp only [y]
      rw [show ((j + 1 : ℕ+) : ℕ) = (j : ℕ) + 1 from rfl, ← hs, hq]
    · have hs := coprimeTailZeta_succ_of_notMem (K := K) (i := (j : ℕ)) (hsucc ▸ hbad) hr
      rw [hsucc] at hs
      have hq_pos : (0 : ℝ) < maxGoodNormBelow K χ j := by
        exact_mod_cast Nat.zero_lt_of_lt (two_le_maxGoodNormBelow hm hj0)
      have hq_lt_Q : (maxGoodNormBelow K χ j : ℝ) < nextChiOneNorm K χ j := by
        exact_mod_cast lt_nextChiOneNorm K hm χ j
      have hQ_pos : (0 : ℝ) < nextChiOneNorm K χ j := hq_pos.trans hq_lt_Q
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hQ_r : (nextChiOneNorm K χ j : ℝ) ^ r < 2 * (maxGoodNormBelow K χ j : ℝ) ^ r := by
        have hlt := (div_lt_iff₀ hq_pos).mp (hJ₁ j hj1)
        calc (nextChiOneNorm K χ j : ℝ) ^ r
            < ((2 : ℝ) ^ ((1 : ℝ) / r) * maxGoodNormBelow K χ j) ^ r :=
              Real.rpow_lt_rpow hQ_pos.le hlt hr0
          _ = 2 * (maxGoodNormBelow K χ j : ℝ) ^ r := by
              rw [Real.mul_rpow (by positivity) hq_pos.le, ← Real.rpow_mul (by norm_num),
                one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_one]
      have hQ_neg : (2 * (maxGoodNormBelow K χ j : ℝ) ^ r + 1)⁻¹ <
          (nextChiOneNorm K χ j : ℝ) ^ (-r) := by
        rw [Real.rpow_neg hQ_pos.le, inv_lt_inv₀ (by positivity) (Real.rpow_pos_of_pos hQ_pos r)]
        linarith
      have hP_le_Q : (nextChiOneNorm K χ j : ℝ) ^ (-r) ≤
          (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (TauCeti.absNorm_asIdeal_real_pos _)
          (by exact_mod_cast absNorm_succ_le_nextChiOneNorm hm χ j) (neg_nonpos.mpr hr0.le)
      have hq1_le_P1 : (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r) ≤
          (maxGoodNormBelow K χ (j + 1) : ℝ) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos
          (by exact_mod_cast Nat.zero_lt_of_lt (two_le_maxGoodNormBelow hm
            (hj0.trans (show j ≤ j + 1 from Nat.le_succ j))))
          (by exact_mod_cast maxGoodNormBelow_le χ (j + 1)) (neg_nonpos.mpr hr0.le)
      have hmon : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → (1 - b) / (1 + b) ≤ (1 - a) / (1 + a) :=
        fun a b _ hab _ ↦ (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
      have hP_lt1 := absNorm_primeOrder_rpow_lt_one K hr0 (j + 1)
      have hQ_lt1 : (nextChiOneNorm K χ j : ℝ) ^ (-r) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg
          (by have : (2 : ℝ) ≤ maxGoodNormBelow K χ j := by
                exact_mod_cast two_le_maxGoodNormBelow hm hj0
              linarith) (neg_lt_zero.mpr hr0)
      have hzeta_eq : coprimeTailZeta K ((j + 1 : ℕ+) : ℕ) m r =
          (1 - (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r)) *
            coprimeTailZeta K (j : ℕ) m r := by
        change coprimeTailZeta K ((j : ℕ) + 1) m r = _
        rw [hs, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
      have hfrac : (1 - (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r)) /
            (1 + (maxGoodNormBelow K χ (j + 1) : ℝ) ^ (-r)) ≤
          (1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r))⁻¹ := by
        have h1 : (1 - (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r)) /
            (1 + (maxGoodNormBelow K χ (j + 1) : ℝ) ^ (-r)) ≤
            (1 - (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r)) /
            (1 + (Ideal.absNorm (primeOrder K (j + 1)).asIdeal : ℝ) ^ (-r)) := by gcongr
        have h2 := hmon _ _ (by positivity) hP_le_Q hP_lt1
        have h3 := hmon _ _ (by positivity) hQ_neg.le hQ_lt1
        have heq_alg : (1 - (2 * (maxGoodNormBelow K χ j : ℝ) ^ r + 1)⁻¹) /
            (1 + (2 * (maxGoodNormBelow K χ j : ℝ) ^ r + 1)⁻¹) =
            (1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r))⁻¹ := by
          rw [Real.rpow_neg hq_pos.le]
          have hnz1 : 2 * (maxGoodNormBelow K χ j : ℝ) ^ r + 1 ≠ 0 := by positivity
          have hnz2 : (maxGoodNormBelow K χ j : ℝ) ^ r ≠ 0 := by positivity
          field_simp [hnz1, hnz2]; ring
        exact h1.trans (h2.trans (h3.trans_eq heq_alg))
      dsimp only [y]
      rw [hzeta_eq, mul_div_right_comm, div_eq_inv_mul (coprimeTailZeta K (j : ℕ) m r)]
      exact mul_le_mul_of_nonneg_right hfrac
        (zero_le_one.trans (one_le_coprimeTailZeta (K := K) (j : ℕ) m hr))
  have hy_ge1 : ∀ j : ℕ+, Jstar ≤ j → 1 ≤ y j := fun j hj ↦ by
    have hanti : ∀ k : ℕ+, j ≤ k → y k ≤ y j := by
      have hind : ∀ n : ℕ, (j : ℕ) ≤ n → ∀ hn : 0 < n, y ⟨n, hn⟩ ≤ y j := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ n hjn ih =>
            intro hn1
            have hstep := hy_anti ⟨n, Nat.lt_of_lt_of_le j.pos hjn⟩
              (hj.trans (show (j : ℕ) ≤ n from hjn))
            have heq : (⟨n, Nat.lt_of_lt_of_le j.pos hjn⟩ + 1 : ℕ+) = ⟨n + 1, hn1⟩ := rfl
            rw [heq] at hstep
            exact hstep.trans (ih (Nat.lt_of_lt_of_le j.pos hjn))
      intro k hk
      exact (hind (k : ℕ) hk k.pos).trans_eq' (by congr 1)
    exact le_of_tendsto hy_lim (eventually_atTop.mpr ⟨j, hanti⟩)
  refine ((Set.finite_Iic (Jstar : ℕ)).preimage PNat.coe_injective.injOn).subset fun j hj ↦ ?_
  rw [Set.mem_preimage, Set.mem_Iic]
  by_contra hgt
  have h1 := hy_ge1 j (le_of_not_ge hgt)
  rw [one_le_div (by positivity : (0 : ℝ) < 1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r))] at h1
  linarith [hj.2.2]

/-- Defining threshold predicate on `j₀ : ℕ+` for `K`, `χ : DirichletCharacter ℂ m`, and `r`:
`j₀ ∉ S_m`, `j_+ ≤ j₀`, tail-zeta lower bounds, and `-1`-prime upper bounds beyond `j₀`. -/
def IsFinitenessThreshold (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (r : ℝ) (j₀ : ℕ+) : Prop :=
  j₀ ∉ badPrimeIndices K m ∧ leastGoodPrimeIndex K χ ≤ j₀ ∧
    (∀ j : ℕ+, j ∉ badPrimeIndices K m → j₀ < j →
      1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r) ≤ coprimeTailZeta K j m r) ∧
    (∀ j : ℕ+, j₀ < j → χ (Ideal.absNorm (primeOrder K j).asIdeal) = -1 →
      (1 - (Ideal.absNorm (primeOrder K j).asIdeal : ℝ) ^ (-r))⁻¹ <
        1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r))

theorem isFinitenessThreshold_iff (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (r : ℝ) (j₀ : ℕ+) :
    IsFinitenessThreshold K χ r j₀ ↔
      j₀ ∉ badPrimeIndices K m ∧ leastGoodPrimeIndex K χ ≤ j₀ ∧
        (∀ j : ℕ+, j ∉ badPrimeIndices K m → j₀ < j →
          1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r) ≤ coprimeTailZeta K j m r) ∧
        (∀ j : ℕ+, j₀ < j → χ (Ideal.absNorm (primeOrder K j).asIdeal) = -1 →
          (1 - (Ideal.absNorm (primeOrder K j).asIdeal : ℝ) ^ (-r))⁻¹ <
            1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r)) :=
  Iff.rfl

private theorem neg_one_cond_of_ge_leastGoodPrimeIndex {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    {χ : DirichletCharacter ℂ m} {j : ℕ+} (hj : leastGoodPrimeIndex K χ ≤ j)
    (hchi : χ (Ideal.absNorm (primeOrder K j).asIdeal) = -1) :
    (1 - (Ideal.absNorm (primeOrder K j).asIdeal : ℝ) ^ (-r))⁻¹ <
      1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r) := by
  let Q : ℕ := maxGoodNormBelow K χ j
  let P : ℕ := Ideal.absNorm (primeOrder K j).asIdeal
  obtain ⟨𝔮, h𝔮1, h𝔮eq⟩ := exists_prime_absNorm_eq_maxGoodNormBelow hm hj
  have hQ_lt_P : Q < P := by
    refine lt_of_le_of_ne (maxGoodNormBelow_le χ j) fun heq ↦ ?_
    have h1 : (1 : ℂ) = -1 :=
      (h𝔮1.symm.trans (by rw [h𝔮eq]; exact congrArg (fun n : ℕ ↦ χ n) heq)).trans hchi
    norm_num at h1
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast two_le_maxGoodNormBelow hm hj
  have hr1 : 0 < r - 1 := by linarith
  have hpow_gt : (Q : ℝ) ^ r + 1 < (P : ℝ) ^ r := by
    have h1 : (Q : ℝ) ^ (r - 1) < ((Q : ℝ) + 1) ^ (r - 1) :=
      Real.rpow_lt_rpow (by linarith) (by linarith) hr1
    have h2 : (1 : ℝ) ≤ ((Q : ℝ) + 1) ^ (r - 1) := Real.one_le_rpow (by linarith) hr1.le
    have hQr : (Q : ℝ) ^ r = (Q : ℝ) * (Q : ℝ) ^ (r - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith : 1 + (r - 1) ≠ 0)]; ring_nf
    have hQ1r : ((Q : ℝ) + 1) ^ r = ((Q : ℝ) + 1) * ((Q : ℝ) + 1) ^ (r - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith : 1 + (r - 1) ≠ 0)]; ring_nf
    have h3 : (Q : ℝ) ^ r + 1 < ((Q : ℝ) + 1) ^ r := by rw [hQr, hQ1r, add_mul, one_mul]; nlinarith
    exact h3.trans_le (Real.rpow_le_rpow (by linarith) (by exact_mod_cast hQ_lt_P) (by linarith))
  have hPr_gt1 : (1 : ℝ) < (P : ℝ) ^ r := by
    have : (1 : ℝ) < (Q : ℝ) ^ r := Real.one_lt_rpow (by linarith) (by linarith)
    linarith
  have hinv_eq : (1 - (P : ℝ) ^ (-r))⁻¹ = 1 + ((P : ℝ) ^ r - 1)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    have hPne : (P : ℝ) ^ r ≠ 0 := by positivity
    have hP1ne : (P : ℝ) ^ r - 1 ≠ 0 := by linarith
    field_simp [hPne, hP1ne]; ring
  rw [hinv_eq, Real.rpow_neg (by positivity)]
  gcongr
  linarith

private theorem exists_finitenessThreshold {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    ∃ n : ℕ, IsFinitenessThreshold K χ r n.succPNat := by
  have hfin1 := exists_finite_coprimeTailZeta_lt hr K hm χ
  have hfin2 := badPrimeIndices_finite K hm.ne'
  let B := hfin1.toFinset ∪ hfin2.toFinset ∪ {leastGoodPrimeIndex K χ}
  let n₀ : ℕ := B.sup fun k ↦ (k : ℕ)
  let j₀ : ℕ+ := n₀.succPNat
  have hj₀_gt : ∀ k ∈ B, k < j₀ := fun k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun t : ℕ+ ↦ (t : ℕ)) hk)
  have hj₀_notMem : j₀ ∉ badPrimeIndices K m := fun h ↦
    (hj₀_gt j₀
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr h)))).false
  have hj₀_ge : leastGoodPrimeIndex K χ ≤ j₀ :=
    (hj₀_gt _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))).le
  refine ⟨n₀, hj₀_notMem, hj₀_ge, fun j hj_notMem hj_gt ↦ ?_, fun j hj_gt hj_chi ↦ ?_⟩
  · by_contra hlt
    have hmem : j ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _
      (hfin1.mem_toFinset.mpr ⟨hj_notMem, hj₀_ge.trans hj_gt.le, not_le.mp hlt⟩))
    exact (hj_gt.trans (hj₀_gt j hmem)).false
  · exact neg_one_cond_of_ge_leastGoodPrimeIndex hr K hm (hj₀_ge.trans hj_gt.le) hj_chi

/-- Least threshold index `j_{K,\chi}(r) : ℕ+` satisfying `IsFinitenessThreshold K χ r`. -/
noncomputable def finitenessThreshold (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (r : ℝ) : ℕ+ := by
  classical
  exact if h : ∃ n : ℕ, IsFinitenessThreshold K χ r n.succPNat
    then (Nat.find h).succPNat else 1

theorem finitenessThreshold_spec {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    IsFinitenessThreshold K χ r (finitenessThreshold K χ r) := by
  classical
  have hex := exists_finitenessThreshold hr K hm χ
  rw [finitenessThreshold, dite_eq_left hex]
  exact Nat.find_spec hex

theorem finitenessThreshold_notMem {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    finitenessThreshold K χ r ∉ badPrimeIndices K m :=
  (finitenessThreshold_spec hr K hm χ).1

theorem finitenessThreshold_ge {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    leastGoodPrimeIndex K χ ≤ finitenessThreshold K χ r :=
  (finitenessThreshold_spec hr K hm χ).2.1

theorem finitenessThreshold_cond1 {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) {j : ℕ+}
    (hj_notMem : j ∉ badPrimeIndices K m) (hj_gt : finitenessThreshold K χ r < j) :
    1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r) ≤ coprimeTailZeta K j m r :=
  (finitenessThreshold_spec hr K hm χ).2.2.1 j hj_notMem hj_gt

theorem finitenessThreshold_cond2 {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) {j : ℕ+}
    (hj_gt : finitenessThreshold K χ r < j)
    (hj_chi : χ (Ideal.absNorm (primeOrder K j).asIdeal) = -1) :
    (1 - (Ideal.absNorm (primeOrder K j).asIdeal : ℝ) ^ (-r))⁻¹ <
      1 + (maxGoodNormBelow K χ j : ℝ) ^ (-r) :=
  (finitenessThreshold_spec hr K hm χ).2.2.2 j hj_gt hj_chi

theorem finitenessThreshold_isLeast {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    IsLeast {j₀ : ℕ+ | IsFinitenessThreshold K χ r j₀} (finitenessThreshold K χ r) := by
  classical
  have hex := exists_finitenessThreshold hr K hm χ
  refine ⟨finitenessThreshold_spec hr K hm χ, fun j₀ hj₀ ↦ ?_⟩
  rw [finitenessThreshold, dite_eq_left hex]
  have hj₀eq : ((j₀ : ℕ) - 1).succPNat = j₀ := PNat.coe_injective (by simp; have := j₀.pos; omega)
  have hmin := Nat.find_min' hex (by rwa [hj₀eq])
  change Nat.find hex + 1 ≤ (j₀ : ℕ)
  have := j₀.pos
  omega

end Papers.arxiv_2605_26482
