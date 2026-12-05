module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of
   Finite Rank-Capped Enots-Wolley Sequences", arXiv:2609.14265,
   https://arxiv.org/abs/2609.14265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14265.Defs

/-!
# Recurrence and Queue Dynamics for Rank-Capped Enots--Wolley Sequences

Queue ordering, finite-loss cutoff, prime-debut factorization, prime recurrence, and absence of a
finite eventual prime cover for the greedy rank-capped Enots--Wolley sequence
`EnotsWolley.enotsWolleyCapped`.

## Main declarations

- Exact-support queue ordering and finite-loss cutoff:
  `EnotsWolley.two_le_of_primeFactors_eq_of_isAllowedSupport`,
  `EnotsWolley.enotsWolleyCapped_lt_of_mem_exactSupportQueue`,
  `EnotsWolley.exactSupportQueue_subset_range_of_infinite`,
  `EnotsWolley.eventually_not_isLocallyAdmissibleAt_of_finite`.
- Prime debuts and exact pairs:
  `EnotsWolley.IsPrimeDebutAt`, `EnotsWolley.isPrimeDebutAt_def`,
  `EnotsWolley.isPrimeDebutAt_iff`, `EnotsWolley.two_le_of_isPrimeDebutAt_of_ne_two`,
  `EnotsWolley.existsUnique_prime_mul_of_isPrimeDebutAt`.
- Prime recurrence and finite-cover obstruction:
  `EnotsWolley.infinite_primeDebuts`,
  `EnotsWolley.infinite_mem_primeFactors_enotsWolleyCapped`,
  `EnotsWolley.infinite_dvd_enotsWolleyCapped`,
  `EnotsWolley.infinite_disjoint_primeFactors_enotsWolleyCapped`.

## Source correspondence

- `01-dynamics.tex` (`\label{sec:dynamics}`, `lines 97–227`):
  FIFO service and finite loss, prime debuts as exact pairs, prime recurrence, and absence of
  a finite eventual prime cover.

## Formalization Notes

None.
-/

@[expose] public section

namespace EnotsWolley

/-! ### Private helper lemmas -/

private lemma primeFactors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Finset.singleton_union]

private lemma mul_primes_mem_allowedRankSet {K p q : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : p * q ∈ allowedRankSet K := by
  refine mem_allowedRankSet.mpr ⟨Nat.mul_pos hp.pos hq.pos, ?_, ?_⟩ <;>
    simp [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      primeFactors_mul_primes hp hq, hpq, hK]

private lemma isAllowedSupport_pair {K p q : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : IsAllowedSupport K {p, q} := by
  refine isAllowedSupport_iff.mpr ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  · simp [Finset.card_pair hpq]
  · simpa [Finset.card_pair hpq] using hK

private lemma isLocallyAdmissibleAt_pair {K n p q : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q)
    (hret : p ∈ (enotsWolleyCapped K (n - 1)).primeFactors)
    (hp2 : p ∉ (enotsWolleyCapped K (n - 2)).primeFactors)
    (hq2 : q ∉ (enotsWolleyCapped K (n - 2)).primeFactors)
    (hq1 : q ∉ (enotsWolleyCapped K (n - 1)).primeFactors) :
    IsLocallyAdmissibleAt K n {p, q} := by
  refine isLocallyAdmissibleAt_iff.mpr (isLocallyAdmissibleSupport_iff.mpr
    ⟨isAllowedSupport_pair hK hp hq hpq, ⟨p, Finset.mem_inter.mpr ⟨by simp, hret⟩⟩, ?_,
      ⟨q, Finset.mem_sdiff.mpr ⟨by simp, hq1⟩⟩⟩)
  rw [Finset.disjoint_left]
  intro r hr hr2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hp2 hr2
  · exact hq2 hr2

private lemma isCandidateAt_mul_primes {K n p q : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q)
    (hunused : ∀ i < n, enotsWolleyCapped K i ≠ p * q)
    (hret : p ∈ (enotsWolleyCapped K (n - 1)).primeFactors)
    (hp2 : p ∉ (enotsWolleyCapped K (n - 2)).primeFactors)
    (hq2 : q ∉ (enotsWolleyCapped K (n - 2)).primeFactors)
    (hq1 : q ∉ (enotsWolleyCapped K (n - 1)).primeFactors) :
    IsCandidateAt K n (p * q) := by
  refine isCandidateAt_iff.mpr
    ⟨hunused, mul_primes_mem_allowedRankSet hK hp hq hpq, ?_⟩
  rw [primeFactors_mul_primes hp hq]
  exact isLocallyAdmissibleAt_pair hK hp hq hpq hret hp2 hq2 hq1

private lemma ne_mul_of_not_mem_primeFactors {K i c Q : ℕ} (hK : 2 ≤ K) (hQ : Q.Prime)
    (hQ_not : Q ∉ (enotsWolleyCapped K i).primeFactors) :
    enotsWolleyCapped K i ≠ c * Q := by
  intro heq
  apply hQ_not
  refine Nat.mem_primeFactors.mpr ⟨hQ, ?_, (enotsWolleyCapped_pos hK i).ne'⟩
  rw [heq]
  exact dvd_mul_left Q c

private lemma exists_unused_in_exactSupportQueue_of_finite_hits {K : ℕ}
    {S : Finset ℕ} (hS : IsAllowedSupport K S)
    (hfin : {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}.Finite) :
    ∃ h ∈ exactSupportQueue S, h ∉ Set.range (enotsWolleyCapped K) := by
  have hS' := isAllowedSupport_iff.mp hS
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hQ_inf : (exactSupportQueue S).Infinite := infinite_exactSupportQueue hSne hS'.1
  have h_hits_fin : (exactSupportQueue S ∩ Set.range (enotsWolleyCapped K)).Finite := by
    refine (hfin.image (enotsWolleyCapped K)).subset ?_
    rintro m ⟨hm_queue, n, rfl⟩
    exact ⟨n, (mem_exactSupportQueue.mp hm_queue).2, rfl⟩
  have h_diff_inf :
      (exactSupportQueue S \
        (exactSupportQueue S ∩ Set.range (enotsWolleyCapped K))).Infinite :=
    hQ_inf.sdiff h_hits_fin
  obtain ⟨h, hh⟩ := h_diff_inf.nonempty
  exact ⟨h, hh.1, fun hr ↦ hh.2 ⟨hh.1, hr⟩⟩

private noncomputable def nextPrimeAbove (m : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (m + 1))

private lemma lt_nextPrimeAbove (m : ℕ) : m < nextPrimeAbove m :=
  Nat.lt_of_succ_le (Classical.choose_spec (Nat.exists_infinite_primes (m + 1))).1

private lemma prime_nextPrimeAbove (m : ℕ) : (nextPrimeAbove m).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (m + 1))).2

private noncomputable def freshPrimeChain (M : ℕ) : ℕ → ℕ
  | 0 => nextPrimeAbove M
  | k + 1 => nextPrimeAbove (freshPrimeChain M k)

private lemma prime_freshPrimeChain (M k : ℕ) : (freshPrimeChain M k).Prime := by
  cases k with
  | zero => exact prime_nextPrimeAbove M
  | succ k => exact prime_nextPrimeAbove (freshPrimeChain M k)

private lemma strictMono_freshPrimeChain (M : ℕ) : StrictMono (freshPrimeChain M) :=
  strictMono_nat_of_lt_succ fun k ↦ lt_nextPrimeAbove (freshPrimeChain M k)

private lemma lt_freshPrimeChain (M k : ℕ) : M < freshPrimeChain M k := by
  induction k with
  | zero => exact lt_nextPrimeAbove M
  | succ k ih => exact ih.trans (lt_nextPrimeAbove (freshPrimeChain M k))

/-! ### FIFO service and finite loss -/

/-- Any term of `enotsWolleyCapped K` whose prime-factor support is an allowed rank-`K` support
must occur at index at least `2`. -/
theorem two_le_of_primeFactors_eq_of_isAllowedSupport {K n : ℕ} {S : Finset ℕ}
    (hS : IsAllowedSupport K S) (hn : (enotsWolleyCapped K n).primeFactors = S) : 2 ≤ n := by
  have h2 : 2 ≤ S.card := (isAllowedSupport_iff.mp hS).2.1
  match n with
  | 0 =>
    rw [enotsWolleyCapped_zero, Nat.primeFactors_one] at hn
    simp [← hn] at h2
  | 1 =>
    rw [enotsWolleyCapped_one, Nat.prime_two.primeFactors] at hn
    simp [← hn] at h2
  | n + 2 => omega

/-- Selected elements of the exact-support queue `exactSupportQueue S` appear in strictly
increasing numerical order along `enotsWolleyCapped K`. -/
theorem enotsWolleyCapped_lt_of_mem_exactSupportQueue {K : ℕ} (hK : 2 ≤ K) {S : Finset ℕ}
    (hS : IsAllowedSupport K S) {i j : ℕ} (hij : i < j)
    (hi : enotsWolleyCapped K i ∈ exactSupportQueue S)
    (hj : enotsWolleyCapped K j ∈ exactSupportQueue S) :
    enotsWolleyCapped K i < enotsWolleyCapped K j := by
  have hi_supp : (enotsWolleyCapped K i).primeFactors = S := (mem_exactSupportQueue.mp hi).2
  have hj_supp : (enotsWolleyCapped K j).primeFactors = S := (mem_exactSupportQueue.mp hj).2
  have hi2 : 2 ≤ i := two_le_of_primeFactors_eq_of_isAllowedSupport hS hi_supp
  have hj_cand : IsCandidateAt K i (enotsWolleyCapped K j) := by
    refine isCandidateAt_iff.mpr ⟨?_, exactSupportQueue_subset_allowedRankSet hS hj, ?_⟩
    · intro k hki heq
      have hkj : k ≠ j := by omega
      exact hkj (injective_enotsWolleyCapped hK heq)
    · have hadm := isLocallyAdmissibleAt_enotsWolleyCapped hK hi2
      rwa [hi_supp, ← hj_supp] at hadm
  have hle : enotsWolleyCapped K i ≤ enotsWolleyCapped K j :=
    enotsWolleyCapped_le_of_isCandidateAt hK hi2 hj_cand
  have hne : enotsWolleyCapped K i ≠ enotsWolleyCapped K j :=
    fun heq ↦ hij.ne (injective_enotsWolleyCapped hK heq)
  exact lt_of_le_of_ne hle hne

/-- If an allowed support `S` is selected infinitely often by `enotsWolleyCapped K`, then every
member of `exactSupportQueue S` eventually occurs in the sequence. -/
theorem exactSupportQueue_subset_range_of_infinite {K : ℕ} (hK : 2 ≤ K) {S : Finset ℕ}
    (hS : IsAllowedSupport K S)
    (hinf : {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}.Infinite) :
    exactSupportQueue S ⊆ Set.range (enotsWolleyCapped K) := by
  intro m hm
  by_contra hm_not
  have hm_supp : m.primeFactors = S := (mem_exactSupportQueue.mp hm).2
  have hm_rank : m ∈ allowedRankSet K := exactSupportQueue_subset_allowedRankSet hS hm
  have hle : ∀ n ∈ {n : ℕ | (enotsWolleyCapped K n).primeFactors = S},
      enotsWolleyCapped K n ≤ m := by
    intro n hn
    have hn_supp : (enotsWolleyCapped K n).primeFactors = S := hn
    have hn2 : 2 ≤ n := two_le_of_primeFactors_eq_of_isAllowedSupport hS hn_supp
    have hcand : IsCandidateAt K n m := by
      refine isCandidateAt_iff.mpr ⟨fun i _ heq ↦ hm_not ⟨i, heq⟩, hm_rank, ?_⟩
      have hadm := isLocallyAdmissibleAt_enotsWolleyCapped hK hn2
      rwa [hn_supp, ← hm_supp] at hadm
    exact enotsWolleyCapped_le_of_isCandidateAt hK hn2 hcand
  have himg_inf :
      (enotsWolleyCapped K '' {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}).Infinite :=
    hinf.image (injective_enotsWolleyCapped hK).injOn
  have himg_sub :
      enotsWolleyCapped K '' {n : ℕ | (enotsWolleyCapped K n).primeFactors = S} ⊆ Set.Iic m := by
    rintro _ ⟨n, hn, rfl⟩
    exact hle n hn
  exact himg_inf ((Set.finite_Iic m).subset himg_sub)

/-- If an allowed support `S` is selected only finitely often by `enotsWolleyCapped K`, then
after some finite index it is never locally admissible. -/
theorem eventually_not_isLocallyAdmissibleAt_of_finite {K : ℕ} (hK : 2 ≤ K) {S : Finset ℕ}
    (hS : IsAllowedSupport K S)
    (hfin : {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ IsLocallyAdmissibleAt K n S := by
  obtain ⟨h, hh_queue, hh_unused⟩ :=
    exists_unused_in_exactSupportQueue_of_finite_hits hS hfin
  have hh_supp : h.primeFactors = S := (mem_exactSupportQueue.mp hh_queue).2
  have hh_rank : h ∈ allowedRankSet K := exactSupportQueue_subset_allowedRankSet hS hh_queue
  let J : Set ℕ := {n : ℕ | 2 ≤ n ∧ IsLocallyAdmissibleAt K n S}
  have hJ_le : ∀ n ∈ J, enotsWolleyCapped K n ≤ h := by
    intro n ⟨hn2, hn_adm⟩
    have hcand : IsCandidateAt K n h :=
      isCandidateAt_iff.mpr ⟨fun i _ heq ↦ hh_unused ⟨i, heq⟩, hh_rank, by rwa [hh_supp]⟩
    exact enotsWolleyCapped_le_of_isCandidateAt hK hn2 hcand
  have hJ_img_fin : (enotsWolleyCapped K '' J).Finite := by
    refine (Set.finite_Iic h).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hJ_le n hn
  have hJ_fin : J.Finite :=
    hJ_img_fin.of_finite_image (injective_enotsWolleyCapped hK).injOn
  obtain ⟨M, hM⟩ := hJ_fin.bddAbove
  refine ⟨max 2 (M + 1), fun n hn hadm ↦ ?_⟩
  have hn_mem : n ∈ J := ⟨by omega, hadm⟩
  have hn_le : n ≤ M := hM hn_mem
  omega

/-! ### Prime debuts are exact pairs -/

/-- Predicate expressing that prime `Q` first occurs in `enotsWolleyCapped K` at index `n`. -/
def IsPrimeDebutAt (K n Q : ℕ) : Prop :=
  Q.Prime ∧ Q ∈ (enotsWolleyCapped K n).primeFactors ∧
    ∀ i < n, Q ∉ (enotsWolleyCapped K i).primeFactors

/-- Definitional expansion of `IsPrimeDebutAt`. -/
theorem isPrimeDebutAt_def (K n Q : ℕ) :
    IsPrimeDebutAt K n Q =
      (Q.Prime ∧ Q ∈ (enotsWolleyCapped K n).primeFactors ∧
        ∀ i < n, Q ∉ (enotsWolleyCapped K i).primeFactors) :=
  rfl

/-- Characterization of `IsPrimeDebutAt`. -/
@[simp, grind =]
theorem isPrimeDebutAt_iff {K n Q : ℕ} :
    IsPrimeDebutAt K n Q ↔
      Q.Prime ∧ Q ∈ (enotsWolleyCapped K n).primeFactors ∧
        ∀ i < n, Q ∉ (enotsWolleyCapped K i).primeFactors :=
  Iff.rfl

/-- Any prime other than `2` that debuts in `enotsWolleyCapped K` does so at index at least `2`. -/
theorem two_le_of_isPrimeDebutAt_of_ne_two {K n Q : ℕ} (hQ2 : Q ≠ 2)
    (hdeb : IsPrimeDebutAt K n Q) : 2 ≤ n := by
  have hQ_mem := (isPrimeDebutAt_iff.mp hdeb).2.1
  match n with
  | 0 => simp [enotsWolleyCapped_zero] at hQ_mem
  | 1 =>
    rw [enotsWolleyCapped_one, Nat.prime_two.primeFactors, Finset.mem_singleton] at hQ_mem
    exact absurd hQ_mem hQ2
  | n + 2 => omega

/-- If a prime `Q` debuts at a greedy selection `n ≥ 2` of `enotsWolleyCapped K`, then
`enotsWolleyCapped K n = c * Q` for a unique prime `c` retained from
`enotsWolleyCapped K (n - 1)`. -/
theorem existsUnique_prime_mul_of_isPrimeDebutAt {K n Q : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n)
    (hdeb : IsPrimeDebutAt K n Q) :
    ∃! c : ℕ, c ∈ (enotsWolleyCapped K (n - 1)).primeFactors ∧ enotsWolleyCapped K n = c * Q := by
  rcases isPrimeDebutAt_iff.mp hdeb with ⟨hQ_prime, hQ_n, hQ_new⟩
  have hadm :=
    isLocallyAdmissibleSupport_iff.mp
      (isLocallyAdmissibleAt_iff.mp (isLocallyAdmissibleAt_enotsWolleyCapped hK hn))
  rcases hadm.2.1 with ⟨c, hc⟩
  rw [Finset.mem_inter] at hc
  rcases hc with ⟨hc_n, hc_prev⟩
  have hc_prime : c.Prime := Nat.prime_of_mem_primeFactors hc_n
  have hc_two : c ∉ (enotsWolleyCapped K (n - 2)).primeFactors :=
    Finset.disjoint_left.mp hadm.2.2.1 hc_n
  have hQ_prev : Q ∉ (enotsWolleyCapped K (n - 1)).primeFactors := hQ_new (n - 1) (by omega)
  have hQ_two : Q ∉ (enotsWolleyCapped K (n - 2)).primeFactors := hQ_new (n - 2) (by omega)
  have hcQ_ne : c ≠ Q := fun heq ↦ hQ_prev (heq ▸ hc_prev)
  have hcand : IsCandidateAt K n (c * Q) :=
    isCandidateAt_mul_primes hK hc_prime hQ_prime hcQ_ne
      (fun i hi ↦ ne_mul_of_not_mem_primeFactors hK hQ_prime (hQ_new i hi))
      hc_prev hc_two hQ_two hQ_prev
  have hle : enotsWolleyCapped K n ≤ c * Q := enotsWolleyCapped_le_of_isCandidateAt hK hn hcand
  have hcop : Nat.Coprime c Q := (Nat.coprime_primes hc_prime hQ_prime).mpr hcQ_ne
  have hdvd : c * Q ∣ enotsWolleyCapped K n :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hc_n) (Nat.dvd_of_mem_primeFactors hQ_n)
  have hge : c * Q ≤ enotsWolleyCapped K n := Nat.le_of_dvd (enotsWolleyCapped_pos hK n) hdvd
  have heq : enotsWolleyCapped K n = c * Q := le_antisymm hle hge
  refine ⟨c, ⟨hc_prev, heq⟩, fun c' hc' ↦ ?_⟩
  exact Nat.mul_right_cancel hQ_prime.pos (hc'.2.symm.trans heq)

/-! ### Prime recurrence -/

private lemma exists_active_prime_of_two_le {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n) :
    ∃ r ∈ (enotsWolleyCapped K (n - 1)).primeFactors,
      r ∉ (enotsWolleyCapped K (n - 2)).primeFactors := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨2, ?_, ?_⟩ <;> simp [Nat.prime_two.primeFactors]
  · have hn1 : 2 ≤ n - 1 := by omega
    have hadm :=
      isLocallyAdmissibleSupport_iff.mp
        (isLocallyAdmissibleAt_iff.mp (isLocallyAdmissibleAt_enotsWolleyCapped hK hn1))
    have hnov := hadm.2.2.2
    rw [show n - 1 - 1 = n - 2 by omega] at hnov
    rcases hnov with ⟨r, hr⟩
    rw [Finset.mem_sdiff] at hr
    exact ⟨r, hr.1, hr.2⟩

/-- For every `K ≥ 2`, infinitely many primes debut along `enotsWolleyCapped K`. -/
theorem infinite_primeDebuts {K : ℕ} (hK : 2 ≤ K) :
    {Q : ℕ | ∃ n, IsPrimeDebutAt K n Q}.Infinite := by
  classical
  by_contra hnot
  have hfin : {Q : ℕ | ∃ n, IsPrimeDebutAt K n Q}.Finite := Set.not_infinite.mp hnot
  let F : Finset ℕ := hfin.toFinset
  let M : ℕ := F.sup id
  obtain ⟨Q, hQ_ge, hQ_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hQ_not_in_F : Q ∉ F := by
    intro hmem
    have hle : Q ≤ M := Finset.le_sup (f := id) hmem
    omega
  have hQ_not_mem : ∀ n, Q ∉ (enotsWolleyCapped K n).primeFactors := by
    intro n hQ_n
    let P : ℕ → Prop := fun k ↦ Q ∈ (enotsWolleyCapped K k).primeFactors
    have hex : ∃ k, P k := ⟨n, hQ_n⟩
    let d : ℕ := Nat.find hex
    have hdeb : IsPrimeDebutAt K d Q :=
      isPrimeDebutAt_iff.mpr ⟨hQ_prime, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩
    exact hQ_not_in_F (hfin.mem_toFinset.mpr ⟨d, hdeb⟩)
  have hbound : ∀ n, enotsWolleyCapped K n ≤ max 2 (M * Q) := by
    intro n
    by_cases hn2 : 2 ≤ n
    · obtain ⟨r, hr_prev, hr_two⟩ := exists_active_prime_of_two_le hK hn2
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_prev
      have hr_in_F : r ∈ F := by
        let P : ℕ → Prop := fun k ↦ r ∈ (enotsWolleyCapped K k).primeFactors
        have hex : ∃ k, P k := ⟨n - 1, hr_prev⟩
        have hdeb : IsPrimeDebutAt K (Nat.find hex) r :=
          isPrimeDebutAt_iff.mpr ⟨hr_prime, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩
        exact hfin.mem_toFinset.mpr ⟨Nat.find hex, hdeb⟩
      have hr_le_M : r ≤ M := Finset.le_sup (f := id) hr_in_F
      have hrQ_ne : r ≠ Q := by omega
      have hcand : IsCandidateAt K n (r * Q) :=
        isCandidateAt_mul_primes hK hr_prime hQ_prime hrQ_ne
          (fun i _ ↦ ne_mul_of_not_mem_primeFactors hK hQ_prime (hQ_not_mem i))
          hr_prev hr_two (hQ_not_mem (n - 2)) (hQ_not_mem (n - 1))
      have hle : enotsWolleyCapped K n ≤ r * Q :=
        enotsWolleyCapped_le_of_isCandidateAt hK hn2 hcand
      exact le_trans hle (le_trans (Nat.mul_le_mul_right Q hr_le_M) (le_max_right 2 (M * Q)))
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · simp
      · simp
  have hrange_inf : (Set.range (enotsWolleyCapped K)).Infinite :=
    Set.infinite_range_of_injective (injective_enotsWolleyCapped hK)
  have hrange_sub : Set.range (enotsWolleyCapped K) ⊆ Set.Iic (max 2 (M * Q)) := by
    rintro _ ⟨n, rfl⟩
    exact hbound n
  exact hrange_inf ((Set.finite_Iic (max 2 (M * Q))).subset hrange_sub)

private lemma infinite_debut_indices_above {K p N₀ : ℕ} (hK : 2 ≤ K) :
    {n : ℕ | N₀ ≤ n ∧ ∃ Q, p < Q ∧ IsPrimeDebutAt K n Q}.Infinite := by
  let I : Set ℕ := {n : ℕ | N₀ ≤ n ∧ ∃ Q, p < Q ∧ IsPrimeDebutAt K n Q}
  let D : Set ℕ := {Q : ℕ | ∃ n, IsPrimeDebutAt K n Q}
  let badPrimes : Finset ℕ :=
    (Finset.range N₀).biUnion fun n ↦ (enotsWolleyCapped K n).primeFactors
  let D_bad : Set ℕ := Set.Iic p ∪ (badPrimes : Set ℕ)
  have hD_bad_fin : D_bad.Finite := (Set.finite_Iic p).union (Finset.finite_toSet badPrimes)
  have h_good_inf : (D \ D_bad).Infinite := (infinite_primeDebuts hK).sdiff hD_bad_fin
  have h_sub : D \ D_bad ⊆ ⋃ n ∈ I, ((enotsWolleyCapped K n).primeFactors : Set ℕ) := by
    intro Q ⟨⟨n, hdeb⟩, hQ_not_bad⟩
    have hpQ : p < Q := by
      by_contra! hle
      exact hQ_not_bad (Or.inl hle)
    have hQ_n : Q ∈ (enotsWolleyCapped K n).primeFactors := (isPrimeDebutAt_iff.mp hdeb).2.1
    have hn_ge : N₀ ≤ n := by
      by_contra! hn_lt
      apply hQ_not_bad
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨n, Finset.mem_range.mpr hn_lt, hQ_n⟩))
    exact Set.mem_biUnion ⟨hn_ge, Q, hpQ, hdeb⟩ hQ_n
  by_contra hI_not
  have hI_fin : I.Finite := Set.not_infinite.mp hI_not
  exact h_good_inf ((hI_fin.biUnion fun n _ ↦ Finset.finite_toSet _).subset h_sub)

private lemma exists_u_locallyAdmissibleAt_add_two {K p N_p n Q : ℕ} (hK : 2 ≤ K)
    (hp : p.Prime) (hpQ : p < Q) (hn_ge : max 3 (N_p + 1) ≤ n)
    (h_no_p : ∀ m ≥ N_p, p ∉ (enotsWolleyCapped K m).primeFactors)
    (hdeb : IsPrimeDebutAt K n Q) :
    ∃ u : ℕ, u.Prime ∧ u < p ∧ IsLocallyAdmissibleAt K (n + 2) {u, p} := by
  obtain ⟨c, ⟨hc_A, han_eq⟩, _⟩ :=
    existsUnique_prime_mul_of_isPrimeDebutAt hK (by omega : 2 ≤ n) hdeb
  rcases isPrimeDebutAt_iff.mp hdeb with ⟨hQ_prime, _, hQ_new⟩
  have hc_prime : c.Prime := Nat.prime_of_mem_primeFactors hc_A
  have hQ_A : Q ∉ (enotsWolleyCapped K (n - 1)).primeFactors := hQ_new (n - 1) (by omega)
  have hcQ_ne : c ≠ Q := fun heq ↦ hQ_A (heq ▸ hc_A)
  have hcp_ne : c ≠ p := by
    intro heq
    exact h_no_p (n - 1) (by omega) (heq ▸ hc_A)
  have han_supp : (enotsWolleyCapped K n).primeFactors = {c, Q} := by
    rw [han_eq, primeFactors_mul_primes hc_prime hQ_prime]
  let B : ℕ := enotsWolleyCapped K (n + 1)
  have hB_pos : 0 < B := enotsWolleyCapped_pos hK (n + 1)
  have hB_adm :=
    isLocallyAdmissibleSupport_iff.mp
      (isLocallyAdmissibleAt_iff.mp
        (isLocallyAdmissibleAt_enotsWolleyCapped hK (by omega : 2 ≤ n + 1)))
  simp only [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at hB_adm
  have hc_not_B : c ∉ B.primeFactors := Finset.disjoint_right.mp hB_adm.2.2.1 hc_A
  have hQ_B : Q ∈ B.primeFactors := by
    rcases hB_adm.2.1 with ⟨r, hr⟩
    rw [Finset.mem_inter, han_supp, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨hr_B, rfl | rfl⟩
    · exact absurd hr_B hc_not_B
    · exact hr_B
  have hQp_cand : IsCandidateAt K (n + 1) (Q * p) := by
    refine isCandidateAt_mul_primes hK hQ_prime hp hpQ.ne' (fun i hi ↦ ?_) ?_ ?_ ?_ ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
      · rw [mul_comm Q p]
        exact ne_mul_of_not_mem_primeFactors hK hQ_prime (hQ_new i hi_lt)
      · rw [han_eq]
        intro heq
        have hc_eq : c = p := Nat.mul_right_cancel hQ_prime.pos (heq.trans (mul_comm Q p))
        exact hcp_ne hc_eq
    · simp [show n + 1 - 1 = n by omega, han_supp]
    · simp only [show n + 1 - 2 = n - 1 by omega]
      exact hQ_A
    · simp only [show n + 1 - 2 = n - 1 by omega]
      exact h_no_p (n - 1) (by omega)
    · simp [show n + 1 - 1 = n by omega, han_supp, hcp_ne.symm, hpQ.ne]
  have hB_le : B ≤ Q * p := enotsWolleyCapped_le_of_isCandidateAt hK (by omega : 2 ≤ n + 1) hQp_cand
  have hp_not_B : p ∉ B.primeFactors := h_no_p (n + 1) (by omega)
  have hB_lt : B < Q * p := by
    refine lt_of_le_of_ne hB_le fun heq ↦ hp_not_B ?_
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hB_pos.ne'⟩
    rw [heq]
    exact dvd_mul_left p Q
  obtain ⟨m, hm_eq⟩ := Nat.dvd_of_mem_primeFactors hQ_B
  have hm_pos : 0 < m := by
    by_contra! hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm_eq
    omega
  have hm_lt : m < p := by
    rw [hm_eq] at hB_lt
    exact Nat.lt_of_mul_lt_mul_left hB_lt
  have hB_card : 2 ≤ B.primeFactors.card := by
    have hr :=
      mem_allowedRankSet.mp (enotsWolleyCapped_mem_allowedRankSet hK (by omega : 2 ≤ n + 1))
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hr
    exact hr.2.1
  have herase : (B.primeFactors.erase Q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hQ_B]
    omega
  obtain ⟨u, hu⟩ := herase
  rw [Finset.mem_erase] at hu
  rcases hu with ⟨huQ_ne, hu_B⟩
  have hu_prime : u.Prime := Nat.prime_of_mem_primeFactors hu_B
  have hu_dvd_m : u ∣ m := by
    have hu_dvd_B : u ∣ Q * m := hm_eq ▸ Nat.dvd_of_mem_primeFactors hu_B
    have hcop : Nat.Coprime u Q := (Nat.coprime_primes hu_prime hQ_prime).mpr huQ_ne
    exact hcop.dvd_of_dvd_mul_left hu_dvd_B
  have hu_lt_p : u < p := lt_of_le_of_lt (Nat.le_of_dvd hm_pos hu_dvd_m) hm_lt
  have hu_c_ne : u ≠ c := fun heq ↦ hc_not_B (heq ▸ hu_B)
  refine ⟨u, hu_prime, hu_lt_p, isLocallyAdmissibleAt_pair hK hu_prime hp hu_lt_p.ne ?_ ?_ ?_ ?_⟩
  · simpa [show n + 2 - 1 = n + 1 by omega] using hu_B
  · simp only [show n + 2 - 2 = n by omega, han_supp, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hu_c_ne rfl
    · exact huQ_ne rfl
  · simp only [show n + 2 - 2 = n by omega, han_supp, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hcp_ne rfl
    · exact hpQ.ne rfl
  · simpa [show n + 2 - 1 = n + 1 by omega] using hp_not_B

/-- Prime recurrence: every prime appears in the prime-factor support of infinitely many terms of
`enotsWolleyCapped K` for `K ≥ 2`. -/
theorem infinite_mem_primeFactors_enotsWolleyCapped {K p : ℕ} (hK : 2 ≤ K) (hp : p.Prime) :
    {n : ℕ | p ∈ (enotsWolleyCapped K n).primeFactors}.Infinite := by
  classical
  by_contra hnot
  have hfin : {n : ℕ | p ∈ (enotsWolleyCapped K n).primeFactors}.Finite :=
    Set.not_infinite.mp hnot
  obtain ⟨M_p, hM_p⟩ := hfin.bddAbove
  let N_p : ℕ := M_p + 1
  have h_no_p : ∀ m ≥ N_p, p ∉ (enotsWolleyCapped K m).primeFactors := fun m hm hmem ↦ by
    have : m ≤ M_p := hM_p hmem
    omega
  let U_p : Finset ℕ := (Finset.range p).filter Nat.Prime
  have h_pair_fin : ∀ u ∈ U_p,
      {n : ℕ | (enotsWolleyCapped K n).primeFactors = {u, p}}.Finite := by
    intro u _
    refine hfin.subset fun n (hn : (enotsWolleyCapped K n).primeFactors = {u, p}) ↦ ?_
    change p ∈ (enotsWolleyCapped K n).primeFactors
    simp [hn]
  have h_exists_unused : ∀ u ∈ U_p,
      ∃ h ∈ exactSupportQueue {u, p}, h ∉ Set.range (enotsWolleyCapped K) := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hu_prime : u.Prime := hu'.2
    have hu_lt : u < p := Finset.mem_range.mp hu'.1
    exact exists_unused_in_exactSupportQueue_of_finite_hits
      (isAllowedSupport_pair hK hu_prime hp hu_lt.ne) (h_pair_fin u hu)
  let h : ℕ → ℕ := fun u ↦ if hu : u ∈ U_p then Classical.choose (h_exists_unused u hu) else 0
  let H : ℕ := U_p.sup h
  let I : Set ℕ := {n : ℕ | max 3 (N_p + 1) ≤ n ∧ ∃ Q, p < Q ∧ IsPrimeDebutAt K n Q}
  have hI_inf : I.Infinite := infinite_debut_indices_above hK
  have hI_bound : ∀ n ∈ I, enotsWolleyCapped K (n + 2) ≤ H := by
    intro n ⟨hn_ge, Q, hpQ, hdeb⟩
    obtain ⟨u, hu_prime, hu_lt, hadm⟩ :=
      exists_u_locallyAdmissibleAt_add_two hK hp hpQ hn_ge h_no_p hdeb
    have hu_mem : u ∈ U_p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_prime⟩
    have hspec := Classical.choose_spec (h_exists_unused u hu_mem)
    have hhu_def : h u = Classical.choose (h_exists_unused u hu_mem) := by simp [h, hu_mem]
    have hhu_queue : h u ∈ exactSupportQueue {u, p} := hhu_def ▸ hspec.1
    have hhu_unused : h u ∉ Set.range (enotsWolleyCapped K) := hhu_def ▸ hspec.2
    have hhu_supp : (h u).primeFactors = {u, p} := (mem_exactSupportQueue.mp hhu_queue).2
    have hhu_rank : h u ∈ allowedRankSet K :=
      exactSupportQueue_subset_allowedRankSet (isAllowedSupport_pair hK hu_prime hp hu_lt.ne)
        hhu_queue
    have hcand : IsCandidateAt K (n + 2) (h u) :=
      isCandidateAt_iff.mpr ⟨fun i _ heq ↦ hhu_unused ⟨i, heq⟩, hhu_rank, by rwa [hhu_supp]⟩
    have hle : enotsWolleyCapped K (n + 2) ≤ h u :=
      enotsWolleyCapped_le_of_isCandidateAt hK (by omega : 2 ≤ n + 2) hcand
    exact le_trans hle (Finset.le_sup (f := h) hu_mem)
  have hinj_shift : Function.Injective (fun n ↦ enotsWolleyCapped K (n + 2)) :=
    (injective_enotsWolleyCapped hK).comp (add_left_injective 2)
  have himg_inf : ((fun n ↦ enotsWolleyCapped K (n + 2)) '' I).Infinite :=
    hI_inf.image hinj_shift.injOn
  have himg_sub : (fun n ↦ enotsWolleyCapped K (n + 2)) '' I ⊆ Set.Iic H := by
    rintro _ ⟨n, hn, rfl⟩
    exact hI_bound n hn
  exact himg_inf ((Set.finite_Iic H).subset himg_sub)

/-- Prime divisibility recurrence: every prime divides infinitely many terms of
`enotsWolleyCapped K` for `K ≥ 2`. -/
theorem infinite_dvd_enotsWolleyCapped {K p : ℕ} (hK : 2 ≤ K) (hp : p.Prime) :
    {n : ℕ | p ∣ enotsWolleyCapped K n}.Infinite :=
  (infinite_mem_primeFactors_enotsWolleyCapped hK hp).mono fun _ hn ↦ Nat.dvd_of_mem_primeFactors hn

/-! ### No finite eventual prime cover -/

/-- For every finite set `T` of primes and `K ≥ 2`, infinitely many terms of `enotsWolleyCapped K`
have prime-factor support disjoint from `T`. -/
theorem infinite_disjoint_primeFactors_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    {n : ℕ | Disjoint (enotsWolleyCapped K n).primeFactors T}.Infinite := by
  classical
  by_contra hnot
  have hfin : {n : ℕ | Disjoint (enotsWolleyCapped K n).primeFactors T}.Finite :=
    Set.not_infinite.mp hnot
  let B₀ : ℕ := ∏ p ∈ T, p
  have hB₀_pos : 0 < B₀ := Finset.prod_pos fun p hp ↦ (hT p hp).pos
  let x : ℕ := freshPrimeChain B₀ 0
  have hx_prime : x.Prime := prime_freshPrimeChain B₀ 0
  let S_cand : Finset ℕ := (Finset.Icc 1 (2 * K + 1)).image (freshPrimeChain B₀)
  have hS_cand_card : S_cand.card = 2 * K + 1 := by
    rw [Finset.card_image_of_injective _ (strictMono_freshPrimeChain B₀).injective, Nat.card_Icc]
    omega
  have h_exists_cutoff : ∀ s ∈ S_cand, ∃ N : ℕ, ∀ m ≥ N, ¬ IsLocallyAdmissibleAt K m {x, s} := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hs_prime : (freshPrimeChain B₀ k).Prime := prime_freshPrimeChain B₀ k
    have hxs_ne : x ≠ freshPrimeChain B₀ k :=
      (strictMono_freshPrimeChain B₀ hk_pos).ne
    have hxs_disj : Disjoint {x, freshPrimeChain B₀ k} T := by
      rw [Finset.disjoint_left]
      intro q hq hqT
      have hq_le : q ≤ B₀ := Nat.le_of_dvd hB₀_pos (Finset.dvd_prod_of_mem (fun p ↦ p) hqT)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact absurd (lt_freshPrimeChain B₀ 0) (not_lt_of_ge hq_le)
      · exact absurd (lt_freshPrimeChain B₀ k) (not_lt_of_ge hq_le)
    have h_pair_fin :
        {n : ℕ | (enotsWolleyCapped K n).primeFactors = {x, freshPrimeChain B₀ k}}.Finite := by
      refine hfin.subset fun n
          (hn : (enotsWolleyCapped K n).primeFactors = {x, freshPrimeChain B₀ k}) ↦ ?_
      change Disjoint (enotsWolleyCapped K n).primeFactors T
      rwa [hn]
    exact eventually_not_isLocallyAdmissibleAt_of_finite hK
      (isAllowedSupport_pair hK hx_prime hs_prime hxs_ne) h_pair_fin
  let cutoff : ℕ → ℕ := fun s ↦
    if hs : s ∈ S_cand then Classical.choose (h_exists_cutoff s hs) else 0
  let M : ℕ := max 2 (S_cand.sup cutoff)
  have hM_cutoff : ∀ s ∈ S_cand, ∀ m ≥ M, ¬ IsLocallyAdmissibleAt K m {x, s} := by
    intro s hs m hm
    have hle : cutoff s ≤ S_cand.sup cutoff := Finset.le_sup (f := cutoff) hs
    have hm' : Classical.choose (h_exists_cutoff s hs) ≤ m := by
      have hspec_def : cutoff s = Classical.choose (h_exists_cutoff s hs) := by
        simp [cutoff, hs]
      omega
    exact Classical.choose_spec (h_exists_cutoff s hs) m hm'
  obtain ⟨n₀, hn₀_x, hn₀_gt⟩ :=
    (infinite_mem_primeFactors_enotsWolleyCapped hK hx_prime).exists_gt (M + 2)
  have hn₀_disj := disjoint_primeFactors_enotsWolleyCapped_add_two hK (n₀ - 2)
  rw [show n₀ - 2 + 2 = n₀ by omega] at hn₀_disj
  have hx_not_two : x ∉ (enotsWolleyCapped K (n₀ - 2)).primeFactors :=
    Finset.disjoint_left.mp hn₀_disj hn₀_x
  obtain ⟨n, hn_ge, hx_in, hx_not_prev⟩ :
      ∃ n ≥ M, x ∈ (enotsWolleyCapped K n).primeFactors ∧
        x ∉ (enotsWolleyCapped K (n - 1)).primeFactors := by
    by_cases hx_prev : x ∈ (enotsWolleyCapped K (n₀ - 1)).primeFactors
    · refine ⟨n₀ - 1, by omega, hx_prev, ?_⟩
      simpa [show n₀ - 1 - 1 = n₀ - 2 by omega] using hx_not_two
    · exact ⟨n₀, by omega, hn₀_x, hx_prev⟩
  let U : Finset ℕ :=
    (enotsWolleyCapped K (n - 1)).primeFactors ∪ (enotsWolleyCapped K n).primeFactors
  have hU_card : U.card ≤ 2 * K := by
    calc U.card ≤ (enotsWolleyCapped K (n - 1)).primeFactors.card +
          (enotsWolleyCapped K n).primeFactors.card := Finset.card_union_le _ _
      _ ≤ K + K := Nat.add_le_add (primeFactors_enotsWolleyCapped_card_le hK (n - 1))
          (primeFactors_enotsWolleyCapped_card_le hK n)
      _ = 2 * K := (two_mul K).symm
  have hnot_sub : ¬ S_cand ⊆ U := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨s, hs_cand, hs_not_U⟩ := Finset.not_subset.mp hnot_sub
  have hs_not_prev : s ∉ (enotsWolleyCapped K (n - 1)).primeFactors :=
    fun hmem ↦ hs_not_U (Finset.mem_union_left _ hmem)
  have hs_not_cur : s ∉ (enotsWolleyCapped K n).primeFactors :=
    fun hmem ↦ hs_not_U (Finset.mem_union_right _ hmem)
  rcases Finset.mem_image.mp hs_cand with ⟨k, hk, rfl⟩
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  have hs_prime : (freshPrimeChain B₀ k).Prime := prime_freshPrimeChain B₀ k
  have hxs_ne : x ≠ freshPrimeChain B₀ k := (strictMono_freshPrimeChain B₀ hk_pos).ne
  have hadm : IsLocallyAdmissibleAt K (n + 1) {x, freshPrimeChain B₀ k} := by
    refine isLocallyAdmissibleAt_pair hK hx_prime hs_prime hxs_ne ?_ ?_ ?_ ?_
    · simpa [show n + 1 - 1 = n by omega] using hx_in
    · simpa [show n + 1 - 2 = n - 1 by omega] using hx_not_prev
    · simpa [show n + 1 - 2 = n - 1 by omega] using hs_not_prev
    · simpa [show n + 1 - 1 = n by omega] using hs_not_cur
  exact hM_cutoff (freshPrimeChain B₀ k) hs_cand (n + 1) (by omega) hadm

end EnotsWolley
