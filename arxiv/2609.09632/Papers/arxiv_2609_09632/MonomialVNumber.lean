module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.Defs
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Monomial Associated Primes, Witness Realization, and Parallelization Matching Equivalence

This module develops the monomial-ideal, associated-prime, and parallelization foundations used
throughout the formalization of Hien–Vu (`arXiv:2609.09632`), proven under standard Lean axioms:

1. **Associated primes and colon helpers**: Noetherian characterization of associated primes via
   colon ideals, containment of minimal primes in associated primes, finset-infimum colon
   distribution, and coordinate variable ideal injectivity / squarefree non-membership.
2. **Monomial associated primes and witness realization**: every associated prime of a monomial
   ideal in finitely many variables over a field is a coordinate variable ideal `coordVarIdeal k S`,
   and both `localVNumber I P` and `vNumber I` are realized by monic monomials.
3. **Edge ideal minimal primes and powers**: identification of `(G.edgeIdeal R).minimalPrimes`
   with minimal vertex covers, exponent-vector characterization of `(G.edgeIdeal R) ^ t`,
   colon degree-drop by one, and the uniform `2 * t - 1` lower bound on `v((G.edgeIdeal k) ^ t)`.
4. **Parallelization matching equivalence**: combinatorial equivalence
   `monomial a 1 ∈ (G.edgeIdeal R) ^ t ↔ 2 * t ≤ (parallelization G a).maxMatchedOn Finset.univ`
   and the exact matching-number characterization of `(G.edgeIdeal k ^ t).colon {monomial a 1} =
   coordVarIdeal k C`.

## Main declarations

- `Papers.arxiv_2609_09632.mem_associatedPrimes_iff_isPrime_exists_colon_eq`,
  `Papers.arxiv_2609_09632.vNumber_eq_sInf_localVNumber`,
  `Papers.arxiv_2609_09632.mem_associatedPrimes_of_colon_eq`,
  `Papers.arxiv_2609_09632.minimalPrimes_subset_associatedPrimes_ideal`,
  `Papers.arxiv_2609_09632.associatedPrimes_nonempty_of_ne_top`,
  `Papers.arxiv_2609_09632.colon_finsetInf`,
  `Papers.arxiv_2609_09632.mem_monomialIdeal_iff`,
  `Papers.arxiv_2609_09632.X_mem_coordVarIdeal_iff`,
  `Papers.arxiv_2609_09632.coordVarIdeal_inj`,
  `Papers.arxiv_2609_09632.squarefreeMonomial_mem_coordVarIdeal_iff`,
  `Papers.arxiv_2609_09632.squarefreeMonomial_notMem_coordVarIdeal_of_disjoint`,
  `Papers.arxiv_2609_09632.squarefreeMonomial_pow_notMem_coordVarIdeal_of_disjoint`
- `Papers.arxiv_2609_09632.exists_coordVarIdeal_of_mem_associatedPrimes`,
  `Papers.arxiv_2609_09632.exists_monomial_colon_eq_of_colon_eq`,
  `Papers.arxiv_2609_09632.exists_monomial_witness_localVNumber`,
  `Papers.arxiv_2609_09632.exists_monomial_witness_vNumber`
- `Papers.arxiv_2609_09632.isMonomialIdeal_edgeIdeal`,
  `Papers.arxiv_2609_09632.edgeIdeal_le_coordVarIdeal_iff`,
  `Papers.arxiv_2609_09632.mem_edgeIdeal_minimalPrimes_iff`,
  `Papers.arxiv_2609_09632.isVertexCover_of_coordVarIdeal_mem_associatedPrimes_pow`,
  `Papers.arxiv_2609_09632.colon_pow_drop_one_of_X_mul_mem`,
  `Papers.arxiv_2609_09632.monomial_one_mem_edgeIdeal_pow_iff_exists_edges`,
  `Papers.arxiv_2609_09632.two_mul_le_degree_of_mem_edgeIdeal_pow`,
  `Papers.arxiv_2609_09632.two_mul_sub_one_le_localVNumber_edgeIdeal_pow`,
  `Papers.arxiv_2609_09632.two_mul_sub_one_le_vNumber_edgeIdeal_pow`
- `Papers.arxiv_2609_09632.finsuppOfFun`,
  `Papers.arxiv_2609_09632.monomial_one_mem_edgeIdeal_pow_iff_parallelization`,
  `Papers.arxiv_2609_09632.parallelization_maxMatchedOn_eq_of_colon_eq`,
  `Papers.arxiv_2609_09632.colon_eq_coordVarIdeal_iff_parallelization`

## Source correspondence

- `stablizationVNumber.tex` (Section 1, lines 280–287;
  Section 2, lines 390–416, 452–455; Section 3, lines 530–590).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### Associated Primes and Colon Helpers -/

section AssociatedPrimesAndColon

/-- Over a Noetherian commutative semiring `R`, `P` is an associated prime of an ideal `I` iff
`P` is prime and `I.colon {f} = P` for some `f : R`. -/
theorem mem_associatedPrimes_iff_isPrime_exists_colon_eq {R : Type*} [CommSemiring R]
    [IsNoetherianRing R] {I P : Ideal R} :
    P ∈ I.associatedPrimes ↔ P.IsPrime ∧ ∃ f : R, I.colon {f} = P := by
  change I.IsAssociatedPrime P ↔ _
  rw [Submodule.isAssociatedPrime_iff]
  simp only [eq_comm]

/-- If `P` is prime and `I.colon {f} = P`, then `P ∈ I.associatedPrimes`. -/
theorem mem_associatedPrimes_of_colon_eq {R : Type*} [CommSemiring R] {I P : Ideal R}
    (hP : P.IsPrime) {f : R} (hf : I.colon {f} = P) : P ∈ I.associatedPrimes :=
  ⟨hP, f, hf ▸ hP.radical.symm⟩

/-- Over a polynomial ring in finitely many variables over a field, `vNumber I` of a monomial
ideal `I` equals `min {v_P(I) | P ∈ Ass(I)}`. -/
theorem vNumber_eq_sInf_localVNumber {V k : Type*} [Finite V] [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    vNumber I = sInf (localVNumber I '' I.associatedPrimes) := by
  refine MvPolynomial.vNumber_eq_sInf_localVNumber_of_forall_nonempty fun P hP ↦ ?_
  obtain ⟨m, -, hcol⟩ := MvPolynomial.exists_monomial_colon_eq_of_mem_associatedPrimes hI hP
  exact ⟨m.sum (fun _ e ↦ e), monomial m (1 : k),
    MvPolynomial.isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum]), hcol⟩

private lemma annihilator_quotient_eq_self {R : Type*} [CommRing R] (I : Ideal R) :
    Module.annihilator R (R ⧸ I) = I := by
  ext r
  rw [Module.mem_annihilator]
  refine ⟨fun h ↦ ?_, fun hr x ↦ ?_⟩
  · have h1 := h (Ideal.Quotient.mk I 1)
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, smul_eq_mul, mul_one,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, smul_eq_mul,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right a hr

/-- Over a Noetherian commutative ring `R`, every minimal prime over `I` is an associated prime
of `I`. -/
theorem minimalPrimes_subset_associatedPrimes_ideal {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) : I.minimalPrimes ⊆ I.associatedPrimes := by
  have : Module.Finite R (R ⧸ I) := Module.Finite.quotient R I
  have hsub := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)
  rwa [annihilator_quotient_eq_self, ← Ideal.ideal_associatedPrimes_eq_quotient] at hsub

/-- Every proper ideal `I ≠ ⊤` in a Noetherian commutative ring has at least one associated
prime. -/
theorem associatedPrimes_nonempty_of_ne_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I ≠ ⊤) : I.associatedPrimes.Nonempty := by
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hI
  exact ⟨P, minimalPrimes_subset_associatedPrimes_ideal I hP⟩

/-- Colon division distributes over finite ideal infima (`Finset.inf`). -/
theorem colon_finsetInf {ι R : Type*} [CommSemiring R] (s : Finset ι) (Q : ι → Ideal R)
    (S : Set R) : (s.inf Q).colon S = s.inf (fun a ↦ (Q a).colon S) := by
  ext x
  simp only [Submodule.mem_colon, Submodule.mem_finsetInf, smul_eq_mul]
  exact ⟨fun h a ha y hy ↦ h y hy a ha, fun h y hy a ha ↦ h a ha y hy⟩

/-- Membership criterion in a monomial ideal `I`: `f ∈ I` iff `monomial α 1 ∈ I` for every
exponent `α ∈ f.support`. -/
theorem mem_monomialIdeal_iff {V R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) {f : MvPolynomial V R} :
    f ∈ I ↔ ∀ α ∈ f.support, monomial α (1 : R) ∈ I :=
  hI.mem_iff

private lemma support_monomial_one' {V R : Type*} [CommSemiring R] [Nontrivial R]
    (α : V →₀ ℕ) : (monomial α (1 : R)).support = {α} := by
  classical rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]

/-- Over `[Nontrivial R]`, `X i ∈ coordVarIdeal R S ↔ i ∈ S`. -/
theorem X_mem_coordVarIdeal_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {i : V} {S : Set V} : (X i : MvPolynomial V R) ∈ coordVarIdeal R S ↔ i ∈ S := by
  classical
  rw [mem_coordVarIdeal_iff, X, support_monomial_one']
  simp only [Finset.mem_singleton, forall_eq, ne_eq]
  refine ⟨fun ⟨j, hj, hne⟩ ↦ ?_, fun hi ↦ ⟨i, hi, by simp⟩⟩
  by_contra hni
  have hji : j = i := by
    by_contra hne'
    exact hne (Finsupp.single_eq_of_ne hne')
  exact hni (hji ▸ hj)

/-- Over `[Nontrivial R]`, `coordVarIdeal R` is injective on vertex subsets. -/
theorem coordVarIdeal_inj {V R : Type*} [CommSemiring R] [Nontrivial R] {S T : Set V}
    (h : coordVarIdeal R S = coordVarIdeal R T) : S = T := by
  ext i
  rw [← X_mem_coordVarIdeal_iff (R := R), h, X_mem_coordVarIdeal_iff]

/-- Over `[Nontrivial R]`, `squarefreeMonomial R T ∈ coordVarIdeal R S ↔ ¬ Disjoint (T : Set V) S`.
-/
theorem squarefreeMonomial_mem_coordVarIdeal_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {T : Finset V} {S : Set V} :
    squarefreeMonomial R T ∈ coordVarIdeal R S ↔ ¬ Disjoint (T : Set V) S := by
  classical
  rw [mem_coordVarIdeal_iff, support_squarefreeMonomial]
  simp only [Finset.mem_singleton, forall_eq, Set.not_disjoint_iff]
  constructor
  · rintro ⟨i, hiS, hne⟩
    refine ⟨i, ?_, hiS⟩
    by_contra hiT
    apply hne
    rw [Finset.sum_apply']
    exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun hji ↦ hiT (hji ▸ hj))
  · rintro ⟨i, hiT, hiS⟩
    refine ⟨i, hiS, ?_⟩
    rw [Finset.sum_apply', Finset.sum_eq_single i
      (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm) (fun hi ↦ (hi hiT).elim),
      Finsupp.single_eq_same]
    exact one_ne_zero

/-- If `T : Finset V` is disjoint from `S : Set V`, then `squarefreeMonomial R T ∉ coordVarIdeal
R S`. -/
theorem squarefreeMonomial_notMem_coordVarIdeal_of_disjoint {V R : Type*} [CommSemiring R]
    [Nontrivial R] {T : Finset V} {S : Set V} (h : Disjoint (T : Set V) S) :
    squarefreeMonomial R T ∉ coordVarIdeal R S :=
  fun hmem ↦ (squarefreeMonomial_mem_coordVarIdeal_iff.mp hmem) h

/-- If `T : Finset V` is disjoint from `S : Set V`, then every power of `squarefreeMonomial R T`
lies outside the prime ideal `coordVarIdeal R S`. -/
theorem squarefreeMonomial_pow_notMem_coordVarIdeal_of_disjoint {V R : Type*} [CommSemiring R]
    [Nontrivial R] [NoZeroDivisors R] {T : Finset V} {S : Set V}
    (h : Disjoint (T : Set V) S) (n : ℕ) :
    squarefreeMonomial R T ^ n ∉ coordVarIdeal R S := by
  intro hmem
  have hP : (coordVarIdeal R S).IsPrime := isPrime_coordVarIdeal R S
  exact squarefreeMonomial_notMem_coordVarIdeal_of_disjoint h (hP.mem_of_pow_mem n hmem)

end AssociatedPrimesAndColon

/-! ### Monomial Associated Primes and Witness Realization -/

section MonomialWitnesses

/-- Every associated prime of a monomial ideal `I` in finitely many variables over a field `k`
is a coordinate variable ideal `coordVarIdeal k S` for some `S : Set V`. -/
theorem exists_coordVarIdeal_of_mem_associatedPrimes {V k : Type*} [Finite V] [Field k]
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    ∃ S : Set V, P = coordVarIdeal k S := by
  obtain ⟨hPprime, f, hcol⟩ := mem_associatedPrimes_iff_isPrime_exists_colon_eq.mp hP
  have hIne : I ≠ ⊤ := fun htop ↦ by
    have hfI : f ∈ I := htop ▸ Submodule.mem_top
    have h1 : (1 : MvPolynomial V k) ∈ P := by
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
      exact hfI
    exact hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  obtain ⟨s, -, hInf, -⟩ := hI.exists_finset_inf_purePowerIdeal_isPrimary hIne
  have hPinf : s.inf (fun a ↦ (purePowerIdeal k a).colon {f}) = P := by
    rw [← colon_finsetInf, ← hInf, hcol]
  obtain ⟨a, -, haP⟩ := Ideal.eq_inf_of_isPrime_inf (hPinf.symm ▸ hPprime)
  have hf_not : f ∉ purePowerIdeal k a := fun hf ↦ by
    have htop : (purePowerIdeal k a).colon {f} = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ Submodule.mem_colon_singleton.mpr (by
        rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ hf)
    rw [haP, hPinf] at htop
    exact hPprime.ne_top htop
  have hprim := (isPPrimary_purePowerIdeal k a).colon_singleton_of_notMem hf_not
  rw [haP, hPinf] at hprim
  exact ⟨(a.support : Set V), hPprime.radical.symm.trans hprim.radical_eq⟩

private lemma exists_pow_squarefree_mem_colon_of_not_le {V k : Type*} [Fintype V] [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {S : Set V}
    [DecidablePred (· ∈ S)] (hnot : ¬ I ≤ coordVarIdeal k S) :
    ∃ N : ℕ, squarefreeMonomial k (Finset.univ.filter (· ∉ S)) ^ N ∈ I := by
  classical
  let T : Finset V := Finset.univ.filter (· ∉ S)
  have hex : ∃ β : V →₀ ℕ, monomial β (1 : k) ∈ I ∧ monomial β (1 : k) ∉ coordVarIdeal k S := by
    by_contra! hall
    apply hnot
    intro f hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun β hβ ↦ ?_
    rw [← mul_one (f.coeff β), ← C_mul_monomial]
    exact Ideal.mul_mem_left _ _ (hall β ((mem_monomialIdeal_iff hI).mp hf β hβ))
  obtain ⟨β, hβI, hβnot⟩ := hex
  rw [mem_coordVarIdeal_iff, support_monomial_one'] at hβnot
  simp only [Finset.mem_singleton, forall_eq, not_exists, not_and, not_not] at hβnot
  let N : ℕ := β.support.sup β
  refine ⟨N, ?_⟩
  have hle : β ≤ N • (T.sum fun j ↦ Finsupp.single j 1) := by
    intro i
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ β.support
    · have hiS : i ∉ S := fun hiS ↦ Finsupp.mem_support_iff.mp hi (hβnot i hiS)
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩
      have hsum : (T.sum fun j ↦ Finsupp.single j 1) i = 1 := by
        rw [Finset.sum_apply', Finset.sum_eq_single i
          (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm) (fun hni ↦ (hni hiT).elim),
          Finsupp.single_eq_same]
      rw [hsum, mul_one]
      exact Finset.le_sup hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  rw [squarefreeMonomial_eq_monomial, monomial_pow, one_pow]
  exact monomial_one_mem_of_le hle hβI

/-- If `IsMonomialIdeal I` and `I.colon {f} = coordVarIdeal k S`, then some monomial
`γ ∈ f.support` also realizes `coordVarIdeal k S` as `I.colon {monomial γ 1}`, with degree at
most `f.totalDegree`. -/
theorem exists_monomial_colon_eq_of_colon_eq {V k : Type*} [Finite V] [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {S : Set V}
    {f : MvPolynomial V k} (hf : I.colon {f} = coordVarIdeal k S) :
    ∃ γ ∈ f.support,
      I.colon {monomial γ (1 : k)} = coordVarIdeal k S ∧
        (monomial γ (1 : k)).totalDegree ≤ f.totalDegree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hle_all : ∀ γ ∈ f.support, coordVarIdeal k S ≤ I.colon {monomial γ (1 : k)} := by
    intro γ hγ
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hiS, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    have hXmf : X i * f ∈ I := by
      have hXi : X i ∈ I.colon {f} := by
        rw [hf]; exact X_mem_coordVarIdeal_iff.mpr hiS
      rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hXi
    have hsupp : Finsupp.single i 1 + γ ∈ (X i * f).support := by
      rw [mem_support_iff, X, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hγ
    have hmon := (mem_monomialIdeal_iff hI).mp hXmf _ hsupp
    rwa [← one_mul (1 : k), ← monomial_mul_monomial, ← X] at hmon
  let T : Finset V := Finset.univ.filter (· ∉ S)
  let u : MvPolynomial V k := squarefreeMonomial k T
  have hTdisj : Disjoint (T : Set V) S := by
    rw [Set.disjoint_left]
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hex_le : ∃ γ ∈ f.support, I.colon {monomial γ (1 : k)} ≤ coordVarIdeal k S := by
    by_contra! hfail
    have hexN : ∀ γ : f.support, ∃ N : ℕ, u ^ N ∈ I.colon {monomial γ.1 (1 : k)} := by
      intro γ
      exact exists_pow_squarefree_mem_colon_of_not_le
        (hI.isMonomialIdeal_colon_singleton_monomial γ.1) (hfail γ.1 γ.2)
    choose N hN using hexN
    let M : ℕ := f.support.attach.sup N
    have huM : u ^ M * f ∈ I := by
      rw [f.as_sum, Finset.mul_sum]
      refine Ideal.sum_mem _ fun γ hγ ↦ ?_
      rw [← mul_one (f.coeff γ), ← C_mul_monomial, mul_left_comm]
      refine Ideal.mul_mem_left _ _ ?_
      have hle : N ⟨γ, hγ⟩ ≤ M := Finset.le_sup (Finset.mem_attach _ ⟨γ, hγ⟩)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hmem : u ^ N ⟨γ, hγ⟩ * monomial γ (1 : k) ∈ I := by
        have hcol := hN ⟨γ, hγ⟩
        rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hcol
      rw [hd, pow_add, mul_assoc, mul_comm (u ^ d), ← mul_assoc]
      exact Ideal.mul_mem_right _ _ hmem
    have huM_P : u ^ M ∈ coordVarIdeal k S := by
      rw [← hf, Submodule.mem_colon_singleton, smul_eq_mul]
      exact huM
    exact squarefreeMonomial_pow_notMem_coordVarIdeal_of_disjoint hTdisj M huM_P
  obtain ⟨γ, hγ, hle⟩ := hex_le
  refine ⟨γ, hγ, le_antisymm hle (hle_all γ hγ), ?_⟩
  rw [totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0)]
  exact le_totalDegree hγ

/-- For any associated prime `P` of a monomial ideal `I`, `localVNumber I P` is realized by a
monic monomial `monomial γ 1`. -/
theorem exists_monomial_witness_localVNumber {V k : Type*} [Finite V] [Field k]
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    ∃ γ : V →₀ ℕ,
      I.colon {monomial γ (1 : k)} = P ∧
        (monomial γ (1 : k)).totalDegree = localVNumber I P := by
  obtain ⟨m, hdeg, hcol⟩ := MvPolynomial.exists_monomial_colon_eq_of_mem_associatedPrimes hI hP
  refine ⟨m, hcol, ?_⟩
  rw [totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0)]
  exact hdeg

/-- For any proper monomial ideal `I ≠ ⊤`, `vNumber I` is realized by a coordinate prime
`coordVarIdeal k S ∈ I.associatedPrimes` and a monic monomial `monomial γ 1`. -/
theorem exists_monomial_witness_vNumber {V k : Type*} [Finite V] [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ S : Set V, ∃ γ : V →₀ ℕ,
      coordVarIdeal k S ∈ I.associatedPrimes ∧
        I.colon {monomial γ (1 : k)} = coordVarIdeal k S ∧
        (monomial γ (1 : k)).totalDegree = vNumber I := by
  have hass : I.associatedPrimes.Nonempty := associatedPrimes_nonempty_of_ne_top hne
  obtain ⟨P, hP, hlocal⟩ := Nat.sInf_mem (hass.image (localVNumber I))
  rw [← vNumber_eq_sInf_localVNumber hI] at hlocal
  obtain ⟨S, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes hI hP
  obtain ⟨γ, hγcol, hγdeg⟩ := exists_monomial_witness_localVNumber hI hP
  exact ⟨S, γ, hP, hγcol,
    le_antisymm (hlocal ▸ hγdeg.le) (vNumber_le_totalDegree_of_monomial hP hγcol)⟩

end MonomialWitnesses

/-! ### Edge Ideal Minimal Primes and Powers -/

section EdgeIdealPowers

/-- Every edge ideal `G.edgeIdeal R` is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal {V R : Type*} [CommSemiring R] (G : SimpleGraph V) :
    IsMonomialIdeal (G.edgeIdeal R) := by
  rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R]
  exact isMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

/-- Over `[Nontrivial R]`, `G.edgeIdeal R ≤ coordVarIdeal R S ↔ G.IsVertexCover S`. -/
theorem edgeIdeal_le_coordVarIdeal_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {S : Set V} :
    G.edgeIdeal R ≤ coordVarIdeal R S ↔ G.IsVertexCover S := by
  classical
  rw [G.edgeIdeal_def R, Ideal.span_le]
  constructor
  · intro h u v hadj
    have hmem : (X u * X v : MvPolynomial V R) ∈ coordVarIdeal R S := h ⟨u, v, hadj, rfl⟩
    rw [X, X, monomial_mul_monomial, one_mul, mem_coordVarIdeal_iff, support_monomial_one']
      at hmem
    simp only [Finset.mem_singleton, forall_eq, Finsupp.add_apply] at hmem
    obtain ⟨i, hiS, hne⟩ := hmem
    by_cases hiu : i = u
    · exact Or.inl (hiu ▸ hiS)
    · by_cases hiv : i = v
      · exact Or.inr (hiv ▸ hiS)
      · rw [Finsupp.single_eq_of_ne hiu, Finsupp.single_eq_of_ne hiv, add_zero] at hne
        exact (hne rfl).elim
  · rintro hcov _ ⟨u, v, hadj, rfl⟩
    rcases hcov hadj with hu | hv
    · exact Ideal.mul_mem_right _ _ (X_mem_coordVarIdeal_iff.mpr hu)
    · exact Ideal.mul_mem_left _ _ (X_mem_coordVarIdeal_iff.mpr hv)

/-- Minimal primes of `G.edgeIdeal R` correspond bijectively to minimal vertex covers of `G`. -/
theorem mem_edgeIdeal_minimalPrimes_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    [NoZeroDivisors R] {G : SimpleGraph V} {P : Ideal (MvPolynomial V R)} :
    P ∈ (G.edgeIdeal R).minimalPrimes ↔
      ∃ C : Set V, G.IsMinimalVertexCover C ∧ P = coordVarIdeal R C := by
  constructor
  · intro hP
    let C : Set V := {v : V | (X v : MvPolynomial V R) ∈ P}
    have hCcov : G.IsVertexCover C := by
      intro u v hadj
      exact hP.isPrime.mem_or_mem (hP.le (mul_X_mem_edgeIdeal_of_adj R hadj))
    have hCP : coordVarIdeal R C ≤ P := by
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact hv
    have hPC : P = coordVarIdeal R C := by
      have : (coordVarIdeal R C).IsPrime := isPrime_coordVarIdeal R C
      exact le_antisymm (hP.2 ⟨this, edgeIdeal_le_coordVarIdeal_iff.mpr hCcov⟩ hCP) hCP
    refine ⟨C, isMinimalVertexCover_iff.mpr ⟨hCcov, fun D hD hDC ↦ ?_⟩, hPC⟩
    have hDprime : (coordVarIdeal R D).IsPrime := isPrime_coordVarIdeal R D
    have hPD : P ≤ coordVarIdeal R D :=
      hP.2 ⟨hDprime, edgeIdeal_le_coordVarIdeal_iff.mpr hD⟩ (hPC ▸ coordVarIdeal_mono R hDC)
    intro v hv
    exact X_mem_coordVarIdeal_iff.mp (hPD (hPC ▸ X_mem_coordVarIdeal_iff.mpr hv))
  · rintro ⟨C, hC, rfl⟩
    refine ⟨⟨isPrime_coordVarIdeal R C, edgeIdeal_le_coordVarIdeal_iff.mpr hC.isVertexCover⟩,
      fun Q ⟨hQprime, hGQ⟩ hQC ↦ ?_⟩
    let D : Set V := {v : V | (X v : MvPolynomial V R) ∈ Q}
    have hDcov : G.IsVertexCover D := fun u v hadj ↦
      hQprime.mem_or_mem (hGQ (mul_X_mem_edgeIdeal_of_adj R hadj))
    have hDC : D ⊆ C := fun v hv ↦ X_mem_coordVarIdeal_iff.mp (hQC hv)
    have hCD : C ⊆ D := (isMinimalVertexCover_iff.mp hC).2 hDcov hDC
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact hCD hv

/-- Every coordinate prime `coordVarIdeal R C ∈ ((G.edgeIdeal R) ^ t).associatedPrimes` arises
from a vertex cover `C` of `G`. -/
theorem isVertexCover_of_coordVarIdeal_mem_associatedPrimes_pow {V R : Type*} [CommSemiring R]
    [Nontrivial R] [NoZeroDivisors R] {G : SimpleGraph V} {C : Set V} {t : ℕ}
    (hP : coordVarIdeal R C ∈ ((G.edgeIdeal R) ^ t).associatedPrimes) :
    G.IsVertexCover C := by
  rw [← edgeIdeal_le_coordVarIdeal_iff (R := R)]
  obtain ⟨_, f, hrad⟩ := hP
  have hpow_le : (G.edgeIdeal R) ^ t ≤ coordVarIdeal R C := by
    rw [hrad]
    intro y hy
    exact Ideal.le_radical (Submodule.mem_colon_singleton.mpr (by
      rw [smul_eq_mul]; exact Ideal.mul_mem_right f _ hy))
  intro x hx
  exact (isPrime_coordVarIdeal R C).mem_of_pow_mem t (hpow_le (Ideal.pow_mem_pow hx t))

private lemma monomial_one_mem_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {J : Ideal (MvPolynomial V R)} (hJ : IsMonomialIdeal J) {a : V →₀ ℕ} {t : ℕ} :
    monomial a (1 : R) ∈ J ^ t ↔
      ∃ β : Fin t → (V →₀ ℕ), (∀ i, monomial (β i) (1 : R) ∈ J) ∧ (∑ i : Fin t, β i) ≤ a := by
  induction t generalizing a with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    simp only [Submodule.mem_top, true_iff]
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  | succ k ih =>
    rw [pow_succ, ← mem_monomialUpperSet_iff (I := J ^ k * J),
      (hJ.pow k).mem_monomialUpperSet_mul_iff hJ]
    constructor
    · rintro ⟨α₁, hα₁, α₂, hα₂, hle⟩
      obtain ⟨β, hβ, hβle⟩ := ih.mp (mem_monomialUpperSet_iff.mp hα₁)
      refine ⟨Fin.snoc β α₂, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using mem_monomialUpperSet_iff.mp hα₂
        | cast j => simpa using hβ j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (add_le_add hβle le_rfl).trans hle
    · rintro ⟨β, hβ, hle⟩
      have hα₁ : monomial (∑ i : Fin k, β i.castSucc) (1 : R) ∈ J ^ k :=
        ih.mpr ⟨fun i : Fin k ↦ β i.castSucc, fun i ↦ hβ i.castSucc, le_rfl⟩
      refine ⟨_, hα₁, β (Fin.last k), hβ (Fin.last k), ?_⟩
      rwa [← Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ β i)]

/-- Dividing a monomial exponent in `J ^ t` (`t ≥ 1`) by a single variable `X s` lowers the power
to `J ^ (t - 1)`. -/
theorem colon_pow_drop_one_of_X_mul_mem {V R : Type*} [CommSemiring R] [Nontrivial R]
    {J : Ideal (MvPolynomial V R)} (hJ : IsMonomialIdeal J) {s : V} {α : V →₀ ℕ} {t : ℕ}
    (ht : 1 ≤ t) (hmem : X s * monomial α (1 : R) ∈ J ^ t) :
    monomial α (1 : R) ∈ J ^ (t - 1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  rw [X, monomial_mul_monomial, one_mul] at hmem
  obtain ⟨β, hβ, hle⟩ := (monomial_one_mem_pow_iff hJ).mp hmem
  rw [monomial_one_mem_pow_iff hJ]
  by_cases hs : (∑ i : Fin (k + 1), β i) s ≤ α s
  · refine ⟨fun j ↦ β j.succ, fun j ↦ hβ j.succ, fun v ↦ ?_⟩
    have hsum_le : (∑ j : Fin k, β j.succ) v ≤ (∑ i : Fin (k + 1), β i) v := by
      rw [Finset.sum_apply', Finset.sum_apply', Fin.sum_univ_succ]
      exact Nat.le_add_left _ _
    by_cases hvs : v = s
    · subst hvs
      exact hsum_le.trans hs
    · have hv := hle v
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvs, zero_add] at hv
      exact hsum_le.trans hv
  · push Not at hs
    have hpos : 0 < ∑ i : Fin (k + 1), β i s := by
      have : (∑ i : Fin (k + 1), β i) s = ∑ i : Fin (k + 1), β i s := by rw [Finset.sum_apply']
      omega
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    refine ⟨fun j ↦ β (i₀.succAbove j), fun j ↦ hβ (i₀.succAbove j), fun v ↦ ?_⟩
    have hsplit : ∑ j : Fin k, β (i₀.succAbove j) v + β i₀ v = ∑ i : Fin (k + 1), β i v := by
      rw [add_comm, Fin.sum_univ_succAbove (fun i ↦ β i v) i₀]
    have hv := hle v
    rw [Finsupp.add_apply, Finset.sum_apply'] at hv
    rw [Finset.sum_apply']
    by_cases hvs : v = s
    · subst hvs
      rw [Finsupp.single_eq_same] at hv
      omega
    · rw [Finsupp.single_eq_of_ne hvs, zero_add] at hv
      omega

/-- A monic monomial `monomial a 1` lies in `(G.edgeIdeal R) ^ t` iff `a` dominates a sum of `t`
edge-endpoint exponent vectors of `G`. -/
theorem monomial_one_mem_edgeIdeal_pow_iff_exists_edges {V R : Type*} [CommSemiring R]
    [Nontrivial R] {G : SimpleGraph V} {a : V →₀ ℕ} {t : ℕ} :
    monomial a (1 : R) ∈ (G.edgeIdeal R) ^ t ↔
      ∃ u v : Fin t → V, (∀ i, G.Adj (u i) (v i)) ∧
        (∑ i : Fin t, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) ≤ a := by
  classical
  rw [monomial_one_mem_pow_iff (isMonomialIdeal_edgeIdeal G)]
  constructor
  · rintro ⟨β, hβ, hle⟩
    have hedge (i : Fin t) :
        ∃ u v : V, G.Adj u v ∧ Finsupp.single u 1 + Finsupp.single v 1 ≤ β i := by
      have hmem := (mem_edgeIdeal_iff.mp (hβ i)) (β i)
        (by rw [support_monomial_one']; exact Finset.mem_singleton_self _)
      rw [isIndepSet_iff, Set.Pairwise] at hmem
      push Not at hmem
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hmem
      refine ⟨u, v, hadj, fun w ↦ ?_⟩
      rw [Finsupp.add_apply]
      by_cases hwu : w = u
      · subst hwu
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv, add_zero]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
      · by_cases hwv : w = v
        · subst hwv
          rw [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_same, zero_add]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
        · rw [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv]
          exact Nat.zero_le _
    choose u v hadj hsub using hedge
    exact ⟨u, v, hadj, (Finset.sum_le_sum fun i _ ↦ hsub i).trans hle⟩
  · rintro ⟨u, v, hadj, hle⟩
    refine ⟨fun i ↦ Finsupp.single (u i) 1 + Finsupp.single (v i) 1, fun i ↦ ?_, hle⟩
    rw [← one_mul (1 : R), ← monomial_mul_monomial, ← X, ← X]
    exact mul_X_mem_edgeIdeal_of_adj R (hadj i)

private lemma finsupp_sum_finset_sum {V ι : Type*} (s : Finset ι) (α : ι → V →₀ ℕ) :
    (∑ i ∈ s, α i).sum (fun _ e ↦ e) = ∑ i ∈ s, (α i).sum (fun _ e ↦ e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih]

private lemma finsupp_sum_le_of_le {V : Type*} {a b : V →₀ ℕ} (h : a ≤ b) :
    (a.sum fun _ e ↦ e) ≤ b.sum fun _ e ↦ e := by
  classical
  exact Finsupp.sum_le_sum_index h (fun _ _ _ _ hle ↦ hle) (fun _ _ ↦ rfl)

/-- Every monic monomial in `(G.edgeIdeal R) ^ t` has degree at least `2 * t`. -/
theorem two_mul_le_degree_of_mem_edgeIdeal_pow {V R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {a : V →₀ ℕ} {t : ℕ}
    (h : monomial a (1 : R) ∈ (G.edgeIdeal R) ^ t) :
    2 * t ≤ a.sum fun _ e ↦ e := by
  obtain ⟨u, v, -, hle⟩ := monomial_one_mem_edgeIdeal_pow_iff_exists_edges.mp h
  have hsum_le := finsupp_sum_le_of_le hle
  rw [finsupp_sum_finset_sum] at hsum_le
  have hterm : ∑ i : Fin t, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1).sum
      (fun _ e ↦ e) = 2 * t := by
    have h1 (i : Fin t) :
        (Finsupp.single (u i) 1 + Finsupp.single (v i) 1).sum (fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    simp [h1, mul_comm]
  omega

/-- For any non-empty graph `G ≠ ⊥` on finite `V`, every local `v`-number of `(G.edgeIdeal k) ^ t`
(`t ≥ 1`) at an associated prime `P` is at least `2 * t - 1`. -/
theorem two_mul_sub_one_le_localVNumber_edgeIdeal_pow {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (hG : G ≠ ⊥) {t : ℕ} (ht : 1 ≤ t) {P : Ideal (MvPolynomial V k)}
    (hP : P ∈ ((G.edgeIdeal k) ^ t).associatedPrimes) :
    2 * t - 1 ≤ localVNumber ((G.edgeIdeal k) ^ t) P := by
  have hpow_mon : IsMonomialIdeal ((G.edgeIdeal k) ^ t) := (isMonomialIdeal_edgeIdeal G).pow t
  obtain ⟨γ, hγcol, hγdeg⟩ := exists_monomial_witness_localVNumber hpow_mon hP
  obtain ⟨C, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes hpow_mon hP
  have hCcov : G.IsVertexCover C :=
    isVertexCover_of_coordVarIdeal_mem_associatedPrimes_pow hP
  obtain ⟨u, v, hadj⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  have hCne : C.Nonempty := (hCcov hadj).elim (fun hu ↦ ⟨u, hu⟩) (fun hv ↦ ⟨v, hv⟩)
  obtain ⟨c, hc⟩ := hCne
  have hXc : (X c : MvPolynomial V k) ∈ ((G.edgeIdeal k) ^ t).colon {monomial γ (1 : k)} := by
    rw [hγcol]
    exact X_mem_coordVarIdeal_iff.mpr hc
  rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hXc
  have hdeg := two_mul_le_degree_of_mem_edgeIdeal_pow hXc
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    at hdeg
  rw [← hγdeg, totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0)]
  omega

/-- For any non-empty graph `G ≠ ⊥` on finite `V`, the `v`-number of `(G.edgeIdeal k) ^ t`
(`t ≥ 1`) is at least `2 * t - 1`. -/
theorem two_mul_sub_one_le_vNumber_edgeIdeal_pow {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (hG : G ≠ ⊥) {t : ℕ} (ht : 1 ≤ t) :
    2 * t - 1 ≤ vNumber ((G.edgeIdeal k) ^ t) := by
  have hpow_mon : IsMonomialIdeal ((G.edgeIdeal k) ^ t) := (isMonomialIdeal_edgeIdeal G).pow t
  have hpow_ne : (G.edgeIdeal k) ^ t ≠ ⊤ := by
    intro htop
    have hle : (G.edgeIdeal k) ^ t ≤ coordVarIdeal k (Set.univ : Set V) := by
      have hGcov : G.IsVertexCover (Set.univ : Set V) := fun _ _ _ ↦ Or.inl trivial
      have hG_le : G.edgeIdeal k ≤ coordVarIdeal k (Set.univ : Set V) :=
        edgeIdeal_le_coordVarIdeal_iff.mpr hGcov
      exact (Ideal.pow_le_self (by omega : t ≠ 0)).trans hG_le
    rw [htop, top_le_iff] at hle
    exact (isPrime_coordVarIdeal k (Set.univ : Set V)).ne_top hle
  obtain ⟨S, γ, hP, hγcol, hγdeg⟩ := exists_monomial_witness_vNumber hpow_mon hpow_ne
  have hlocal := two_mul_sub_one_le_localVNumber_edgeIdeal_pow hG ht hP
  have hle_local : localVNumber ((G.edgeIdeal k) ^ t) (coordVarIdeal k S) ≤
      (monomial γ (1 : k)).totalDegree :=
    localVNumber_le_totalDegree_of_monomial hγcol
  omega

end EdgeIdealPowers

/-! ### Parallelization Matching Equivalence -/

section ParallelizationEquiv

/-- Bundling a weight function `a : V → ℕ` on a `Fintype V` into a finitely supported exponent
vector `V →₀ ℕ`. -/
noncomputable def finsuppOfFun {V : Type*} [Fintype V] (a : V → ℕ) : V →₀ ℕ :=
  Finsupp.onFinset Finset.univ a (fun _ _ ↦ Finset.mem_univ _)

lemma finsuppOfFun_def {V : Type*} [Fintype V] (a : V → ℕ) :
    finsuppOfFun a = Finsupp.onFinset Finset.univ a (fun _ _ ↦ Finset.mem_univ _) := (rfl)

@[simp]
lemma finsuppOfFun_apply {V : Type*} [Fintype V] (a : V → ℕ) (v : V) :
    finsuppOfFun a v = a v := (rfl)

private lemma card_sigma_fin_eq_sum {V : Type*} [Fintype V] (a : V →₀ ℕ) :
    Fintype.card (Σ v : V, Fin (a v)) = a.sum fun _ e ↦ e := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.card_sigma]
  simp only [Fintype.card_fin]

private lemma exists_emb_adj_of_isMatchOn {W : Type*} (H : SimpleGraph W) :
    ∀ (t : ℕ) (S : Finset W) (m : W → Option W),
      H.IsMatchOn S m → 2 * t ≤ matchedOn S m →
      ∃ e : (Fin t ⊕ Fin t) ↪ W,
        (∀ x, e x ∈ S) ∧ ∀ i : Fin t, H.Adj (e (Sum.inl i)) (e (Sum.inr i)) := by
  classical
  intro t
  induction t with
  | zero =>
    intro S m _ _
    refine ⟨⟨Sum.elim Fin.elim0 Fin.elim0, fun x y _ ↦ ?_⟩, ?_, fun i ↦ Fin.elim0 i⟩
    · rcases x with i | i <;> exact Fin.elim0 i
    · rintro (i | i) <;> exact Fin.elim0 i
  | succ k ih =>
    intro S m hm hle
    have hpos : 0 < matchedOn S m := by omega
    rw [matchedOn_def, Finset.card_pos] at hpos
    obtain ⟨u, hu⟩ := hpos
    obtain ⟨huS, hmu⟩ := Finset.mem_filter.mp hu
    obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
    have hvS : v ∈ S := (hm.1 u v huv).2.1
    have hadj : H.Adj u v := (hm.1 u v huv).2.2
    have hne : u ≠ v := H.ne_of_adj hadj
    have hvu : m v = some u := hm.2 u v huv
    let S' : Finset W := (S.erase u).erase v
    let m' : W → Option W := fun z ↦ if z = u ∨ z = v then none else m z
    have hm' : H.IsMatchOn S' m' := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [m'] at hxy
        split_ifs at hxy with h
        push Not at h
        have hyu : y ≠ u := fun hy ↦
          h.2 (Option.some.inj ((hm.2 x y hxy).symm.trans (hy ▸ huv)))
        have hyv : y ≠ v := fun hy ↦
          h.1 (Option.some.inj ((hm.2 x y hxy).symm.trans (hy ▸ hvu)))
        exact ⟨Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, (hm.1 x y hxy).1⟩⟩,
          Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, (hm.1 x y hxy).2.1⟩⟩,
          (hm.1 x y hxy).2.2⟩
      · dsimp only [m'] at hxy ⊢
        split_ifs at hxy with hx
        push Not at hx
        have hyu : y ≠ u := fun hy ↦
          hx.2 (Option.some.inj ((hm.2 x y hxy).symm.trans (hy ▸ huv)))
        have hyv : y ≠ v := fun hy ↦
          hx.1 (Option.some.inj ((hm.2 x y hxy).symm.trans (hy ▸ hvu)))
        simp only [hyu, hyv, or_self, ↓reduceIte, hm.2 x y hxy]
    have hcard : matchedOn S m = matchedOn S' m' + 2 := by
      have hset : S.filter (fun z ↦ (m z).isSome) =
          insert u (insert v (S'.filter fun z ↦ (m' z).isSome)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hzu : z = u
        · subst hzu; simp [huS, huv]
        · by_cases hzv : z = v
          · subst hzv; simp [hvS, hvu, hne.symm]
          · simp [S', m', hzu, hzv]
      rw [matchedOn_def, matchedOn_def, hset,
        Finset.card_insert_of_notMem (by simp [hne, S']),
        Finset.card_insert_of_notMem (by simp [S'])]
    obtain ⟨e', he'S, he'adj⟩ := ih S' m' hm' (by omega)
    let f : Fin (k + 1) ⊕ Fin (k + 1) → W :=
      Sum.elim (Fin.cases u (fun j ↦ e' (Sum.inl j))) (Fin.cases v (fun j ↦ e' (Sum.inr j)))
    have hnot_u : ∀ x, e' x ≠ u := fun x hx ↦
      (by simp [S'] : u ∉ S') (hx ▸ he'S x)
    have hnot_v : ∀ x, e' x ≠ v := fun x hx ↦
      (by simp [S'] : v ∉ S') (hx ▸ he'S x)
    have hf_inj : Function.Injective f := by
      rintro (i₁ | i₁) (i₂ | i₂) h
      · induction i₁ using Fin.cases with
        | zero =>
          induction i₂ using Fin.cases with
          | zero => rfl
          | succ j₂ => exact False.elim (hnot_u _ (h.symm : e' (Sum.inl j₂) = u))
        | succ j₁ =>
          induction i₂ using Fin.cases with
          | zero => exact False.elim (hnot_u _ (h : e' (Sum.inl j₁) = u))
          | succ j₂ =>
            have hinj : (Sum.inl j₁ : Fin k ⊕ Fin k) = Sum.inl j₂ := e'.injective h
            cases hinj
            rfl
      · induction i₁ using Fin.cases with
        | zero =>
          induction i₂ using Fin.cases with
          | zero => exact False.elim (hne (h : u = v))
          | succ j₂ => exact False.elim (hnot_u _ (h.symm : e' (Sum.inr j₂) = u))
        | succ j₁ =>
          induction i₂ using Fin.cases with
          | zero => exact False.elim (hnot_v _ (h : e' (Sum.inl j₁) = v))
          | succ j₂ =>
            have hinj : (Sum.inl j₁ : Fin k ⊕ Fin k) = Sum.inr j₂ := e'.injective h
            cases hinj
      · induction i₁ using Fin.cases with
        | zero =>
          induction i₂ using Fin.cases with
          | zero => exact False.elim (hne.symm (h : v = u))
          | succ j₂ => exact False.elim (hnot_v _ (h.symm : e' (Sum.inl j₂) = v))
        | succ j₁ =>
          induction i₂ using Fin.cases with
          | zero => exact False.elim (hnot_u _ (h : e' (Sum.inr j₁) = u))
          | succ j₂ =>
            have hinj : (Sum.inr j₁ : Fin k ⊕ Fin k) = Sum.inl j₂ := e'.injective h
            cases hinj
      · induction i₁ using Fin.cases with
        | zero =>
          induction i₂ using Fin.cases with
          | zero => rfl
          | succ j₂ => exact False.elim (hnot_v _ (h.symm : e' (Sum.inr j₂) = v))
        | succ j₁ =>
          induction i₂ using Fin.cases with
          | zero => exact False.elim (hnot_v _ (h : e' (Sum.inr j₁) = v))
          | succ j₂ =>
            have hinj : (Sum.inr j₁ : Fin k ⊕ Fin k) = Sum.inr j₂ := e'.injective h
            cases hinj
            rfl
    refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
    · rintro (i | i) <;> induction i using Fin.cases with
      | zero => simp [f, huS, hvS]
      | succ j =>
        exact Finset.erase_subset u S (Finset.erase_subset v (S.erase u) (he'S _))
    · intro i
      induction i using Fin.cases with
      | zero => exact hadj
      | succ j => exact he'adj j

/-- **Parallelization matching equivalence**: `monomial a (1 : R) ∈ (G.edgeIdeal R) ^ t` if and
only if the vertex parallelization `parallelization G a` admits a matching covering at least `2 * t`
vertices. -/
theorem monomial_one_mem_edgeIdeal_pow_iff_parallelization {V R : Type*} [Fintype V]
    [CommSemiring R] [Nontrivial R] {G : SimpleGraph V} {a : V →₀ ℕ} {t : ℕ} :
    monomial a (1 : R) ∈ (G.edgeIdeal R) ^ t ↔
      2 * t ≤ (parallelization G a).maxMatchedOn Finset.univ := by
  classical
  constructor
  · intro hmem
    obtain ⟨u, v, hadj, hle⟩ := monomial_one_mem_edgeIdeal_pow_iff_exists_edges.mp hmem
    let vert : Fin t ⊕ Fin t → V := Sum.elim u v
    have hcard (w : V) : Fintype.card {e : Fin t ⊕ Fin t // vert e = w} ≤ a w := by
      rw [Fintype.card_subtype]
      have hsplit : (Finset.univ.filter fun e : Fin t ⊕ Fin t ↦ vert e = w).card =
          (Finset.univ.filter fun i : Fin t ↦ u i = w).card +
            (Finset.univ.filter fun i : Fin t ↦ v i = w).card := by
        have hmap : Finset.univ.filter (fun e : Fin t ⊕ Fin t ↦ vert e = w) =
            (Finset.univ.filter (fun i : Fin t ↦ u i = w)).map
              ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter (fun i : Fin t ↦ v i = w)).map
              ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (i | i) <;> simp [vert]
        rw [hmap, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨j, _, h⟩
        cases h
      have hsum : (Finset.univ.filter fun i : Fin t ↦ u i = w).card +
            (Finset.univ.filter fun i : Fin t ↦ v i = w).card =
          (∑ i : Fin t, (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ))) w := by
        rw [Finset.sum_apply']
        simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
          Finset.card_filter]
      calc (Finset.univ.filter fun e : Fin t ⊕ Fin t ↦ vert e = w).card
        _ = (∑ i : Fin t,
            (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ))) w :=
          hsplit.trans hsum
        _ ≤ a w := hle w
    let φ (w : V) : {e : Fin t ⊕ Fin t // vert e = w} ↪ Fin (a w) :=
      (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hcard w))
    let embFun (e : Fin t ⊕ Fin t) : Σ w : V, Fin (a w) := ⟨vert e, φ (vert e) ⟨e, rfl⟩⟩
    have hemb_inj : Function.Injective embFun := by
      intro e₁ e₂ heq
      have hgen : ∀ (w₁ w₂ : V) (h₁ : vert e₁ = w₁) (h₂ : vert e₂ = w₂),
          (⟨w₁, φ w₁ ⟨e₁, h₁⟩⟩ : Σ w, Fin (a w)) = ⟨w₂, φ w₂ ⟨e₂, h₂⟩⟩ → e₁ = e₂ := by
        rintro w₁ _ h₁ h₂ hs
        obtain ⟨rfl, hsnd⟩ := Sigma.ext_iff.mp hs
        exact congrArg Subtype.val ((φ w₁).injective (eq_of_heq hsnd))
      exact hgen (vert e₁) (vert e₂) rfl rfl heq
    let emb : (Fin t ⊕ Fin t) ↪ Σ w : V, Fin (a w) := ⟨embFun, hemb_inj⟩
    let m : (Σ w : V, Fin (a w)) → Option (Σ w : V, Fin (a w)) := fun x ↦
      if h : ∃ e, emb e = x then some (emb (Sum.swap h.choose)) else none
    have hm_apply (e : Fin t ⊕ Fin t) : m (emb e) = some (emb (Sum.swap e)) := by
      dsimp only [m]
      split_ifs with h
      · exact congrArg (some ∘ emb ∘ Sum.swap) (emb.injective h.choose_spec)
      · exact (h ⟨e, rfl⟩).elim
    have hm : (parallelization G a).IsMatchOn Finset.univ m := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [m] at hxy
        split_ifs at hxy with hex
        cases hxy
        have hxeq : x.1 = (emb hex.choose).1 := congrArg Sigma.fst hex.choose_spec.symm
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
        rw [parallelization_adj, hxeq]
        rcases hex.choose with i | i
        · exact hadj i
        · exact (hadj i).symm
      · dsimp only [m] at hxy
        split_ifs at hxy with hex
        cases hxy
        rw [hm_apply, Sum.swap_swap, hex.choose_spec]
    have hfilter : Finset.univ.filter (fun x ↦ (m x).isSome) = Finset.univ.map emb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hsome
        dsimp only [m] at hsome
        split_ifs at hsome with hex
        · exact ⟨hex.choose, hex.choose_spec⟩
        · simp at hsome
      · rintro ⟨e, rfl⟩
        rw [hm_apply]
        rfl
    have hmatched : matchedOn Finset.univ m = 2 * t := by
      rw [matchedOn_def, hfilter, Finset.card_map, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin]
      omega
    exact hmatched ▸ matchedOn_le_maxMatchedOn hm
  · intro hle
    obtain ⟨m, hm, hmax⟩ := (parallelization G a).exists_isMatchOn_maxMatchedOn Finset.univ
    obtain ⟨e, -, headj⟩ := exists_emb_adj_of_isMatchOn (parallelization G a) t Finset.univ m hm
      (hmax.symm ▸ hle)
    rw [monomial_one_mem_edgeIdeal_pow_iff_exists_edges]
    refine ⟨fun i ↦ (e (Sum.inl i)).1, fun i ↦ (e (Sum.inr i)).1,
      fun i ↦ parallelization_adj.mp (headj i), fun w ↦ ?_⟩
    let φ : {x : Fin t ⊕ Fin t // (e x).1 = w} → Fin (a w) := fun ⟨x, hx⟩ ↦
      hx ▸ (e x).2
    have hφ_inj : Function.Injective φ := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
      have hgen : ∀ (w₁ w₂ : V) (h₁ : w₁ = w) (h₂ : w₂ = w)
          (y₁ : Fin (a w₁)) (y₂ : Fin (a w₂)),
          (h₁ ▸ y₁ : Fin (a w)) = (h₂ ▸ y₂ : Fin (a w)) →
          (⟨w₁, y₁⟩ : Σ v, Fin (a v)) = ⟨w₂, y₂⟩ := by
        rintro _ _ rfl rfl y₁ y₂ rfl
        rfl
      have hsig : e x₁ = e x₂ := hgen (e x₁).1 (e x₂).1 hx₁ hx₂ (e x₁).2 (e x₂).2 h
      exact Subtype.ext (e.injective hsig)
    have hcard_le : Fintype.card {x : Fin t ⊕ Fin t // (e x).1 = w} ≤ a w := by
      simpa using Fintype.card_le_of_injective φ hφ_inj
    have hsum : (∑ i : Fin t, (Finsupp.single (e (Sum.inl i)).1 (1 : ℕ) +
          Finsupp.single (e (Sum.inr i)).1 (1 : ℕ))) w =
        Fintype.card {x : Fin t ⊕ Fin t // (e x).1 = w} := by
      rw [Finset.sum_apply', Fintype.card_subtype]
      have hmap : Finset.univ.filter (fun x : Fin t ⊕ Fin t ↦ (e x).1 = w) =
          (Finset.univ.filter (fun i : Fin t ↦ (e (Sum.inl i)).1 = w)).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter (fun i : Fin t ↦ (e (Sum.inr i)).1 = w)).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (i | i) <;> simp
      rw [hmap, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
      · simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
          Finset.card_filter]
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨j, _, h⟩
        cases h
    exact hsum.symm ▸ hcard_le

/-- If `a` has degree `2 * t - 1` (`1 ≤ t`) and `((G.edgeIdeal k) ^ t).colon {monomial a 1} =
coordVarIdeal k C` with `C.Nonempty`, then `(parallelization G a).maxMatchedOn Finset.univ =
2 * (t - 1)`. -/
theorem parallelization_maxMatchedOn_eq_of_colon_eq {V k : Type*} [Fintype V] [Field k]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1) {C : Set V} (hC : C.Nonempty)
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C) :
    (parallelization G a).maxMatchedOn Finset.univ = 2 * (t - 1) := by
  have hcard_eq : (Finset.univ : Finset (Σ v : V, Fin (a v))).card = 2 * t - 1 := by
    rw [Finset.card_univ, card_sigma_fin_eq_sum, hdeg]
  have hle_card : (parallelization G a).maxMatchedOn Finset.univ ≤ 2 * t - 1 :=
    hcard_eq ▸ (parallelization G a).maxMatchedOn_le_card Finset.univ
  obtain ⟨r, hr⟩ := (parallelization G a).even_maxMatchedOn Finset.univ
  have hle : (parallelization G a).maxMatchedOn Finset.univ ≤ 2 * (t - 1) := by omega
  obtain ⟨c, hc⟩ := hC
  have hXc : (X c : MvPolynomial V k) ∈ ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} := by
    rw [hcol]
    exact X_mem_coordVarIdeal_iff.mpr hc
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hXc
  have hdrop := colon_pow_drop_one_of_X_mul_mem (isMonomialIdeal_edgeIdeal G) ht hXc
  have hge := monomial_one_mem_edgeIdeal_pow_iff_parallelization.mp hdrop
  omega

/-- Parallelization matching-number characterization of when `((G.edgeIdeal k) ^ t).colon
{monomial a 1} = coordVarIdeal k C`. -/
theorem colon_eq_coordVarIdeal_iff_parallelization {V k : Type*} [Fintype V] [Field k]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ} {C : Set V} :
    ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C ↔
      (∀ c ∈ C,
        2 * t ≤ (parallelization G (a + Finsupp.single c (1 : ℕ))).maxMatchedOn Finset.univ) ∧
      (∀ δ : V →₀ ℕ, (δ.support : Set V) ⊆ Cᶜ →
        (parallelization G (a + δ)).maxMatchedOn Finset.univ < 2 * t) := by
  have hJ_mon : IsMonomialIdeal (((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)}) :=
    ((isMonomialIdeal_edgeIdeal G).pow t).isMonomialIdeal_colon_singleton_monomial a
  constructor
  · intro hcol
    refine ⟨fun c hc ↦ ?_, fun δ hδ ↦ ?_⟩
    · have hXc :
          (X c : MvPolynomial V k) ∈ ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} := by
        rw [hcol]
        exact X_mem_coordVarIdeal_iff.mpr hc
      rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
        add_comm] at hXc
      have h := monomial_one_mem_edgeIdeal_pow_iff_parallelization.mp hXc
      rwa [Finsupp.coe_add] at h
    · by_contra! hge
      rw [← Finsupp.coe_add] at hge
      have hmem := (monomial_one_mem_edgeIdeal_pow_iff_parallelization (R := k)).mpr hge
      rw [add_comm a δ, ← one_mul (1 : k), ← monomial_mul_monomial] at hmem
      have hδmem : monomial δ (1 : k) ∈ coordVarIdeal k C := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
        exact hmem
      rw [mem_coordVarIdeal_iff, support_monomial_one'] at hδmem
      simp only [Finset.mem_singleton, forall_eq] at hδmem
      obtain ⟨i, hiC, hi_ne⟩ := hδmem
      exact hδ (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hi_ne)) hiC
  · rintro ⟨hC, hCc⟩
    refine le_antisymm ?_ ?_
    · rw [hJ_mon.eq_span_monomial, Ideal.span_le]
      rintro _ ⟨δ, hδmem, rfl⟩
      change monomial δ (1 : k) ∈ ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} at hδmem
      by_contra hnot
      rw [SetLike.mem_coe, mem_coordVarIdeal_iff, support_monomial_one'] at hnot
      simp only [Finset.mem_singleton, forall_eq, not_exists, not_and, not_not] at hnot
      have hsub : (δ.support : Set V) ⊆ Cᶜ := fun i hi hiC ↦
        Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hi) (hnot i hiC)
      have hlt := hCc δ hsub
      rw [← Finsupp.coe_add] at hlt
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul,
        add_comm δ a] at hδmem
      have hge := monomial_one_mem_edgeIdeal_pow_iff_parallelization.mp hδmem
      omega
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X,
        monomial_mul_monomial, one_mul, add_comm]
      have h := hC c hc
      rw [← Finsupp.coe_add] at h
      exact monomial_one_mem_edgeIdeal_pow_iff_parallelization.mpr h

end ParallelizationEquiv

end Papers.arxiv_2609_09632
