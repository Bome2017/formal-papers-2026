module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18054.Setup
public import Papers.arxiv_2609_18054.TargetDynamics

import Papers.arxiv_2609_18054.Recurrence
import Papers.arxiv_2609_18054.WeightedCounts
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin

/-!
# Surjectivity of the Enots--Wolley Sequence

Formalizes Section 9 (`\label{sec:surjectivity}`, `07-surjectivity.tex`) and the main
surjectivity theorem (`\label{thm:main}`, `00-introduction.tex`) of `arXiv:2609.18054`:
nonsaturation of a prime set `T` of size at least two forces `T` to be an eventual prime cover,
two disjoint finite prime sets cannot both be eventual prime covers, and consequently the
Enots--Wolley sequence `ewSeq` is a bijection from `{n ≥ 1}` onto
`{1, 2} ∪ {m ≥ 1 : ω(m) ≥ 2}`.

## Main declarations
- Nonsaturation forces an eventual cover: `isEventualPrimeCover_of_not_isSaturated`.
- Impossibility of disjoint eventual covers: `not_isEventualPrimeCover_and_disjoint`.
- Surjectivity and saturation: `exists_ewSeq_eq_of_mem_eligibleSet`, `isSaturated_of_two_le_card`,
  `ewSeq_bijOn_eligibleSet`.
- Non-vacuity range check: `ewSeq_hits_twelve_and_misses_four`.

## Source correspondence
- `07-surjectivity.tex`:
  - `\label{lem:nonsaturation-cover}`: `isEventualPrimeCover_of_not_isSaturated`.
  - `\label{lem:disjoint-covers}`: `not_isEventualPrimeCover_and_disjoint`.
  - Proof of `\label{thm:main}`: `exists_ewSeq_eq_of_mem_eligibleSet`,
    `ewSeq_bijOn_eligibleSet`.
- `00-introduction.tex`:
  - `\label{thm:main}`: `ewSeq_bijOn_eligibleSet`.
- `proof-outline.tex`:
  - Saturation equivalence: `isSaturated_of_two_le_card`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_18054

/-- Nonsaturation forces an eventual cover: if `T` is a finite set of at least two primes and
`IsSaturated T` fails, then `T` is an eventual prime cover. -/
theorem isEventualPrimeCover_of_not_isSaturated {T : Finset ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hcard : 2 ≤ T.card) (hnsat : ¬ IsSaturated T) :
    IsEventualPrimeCover T := by
  rw [isEventualPrimeCover_iff_finite_isTFree]
  refine ⟨hT, ?_⟩
  by_contra hinf_free
  change {n : ℕ | 1 ≤ n ∧ IsTFree T (ewSeq n)}.Infinite at hinf_free
  obtain ⟨n₀, hcut⟩ := exists_negSatCutoff_of_not_isSaturated hnsat
  obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hinf_dvd := infinite_dvd_ewSeq_of_prime (hT p hpT)
  have hinf_cov : {i : ℕ | 1 ≤ i ∧ IsTCovered T (ewSeq i)}.Infinite := by
    refine hinf_dvd.mono ?_
    rintro i ⟨hi1, hpi⟩
    refine ⟨hi1, (isTCovered_iff_inter_nonempty ⟨p, hpT⟩ (ewSeq i)).mpr ?_⟩
    exact ⟨p, Finset.mem_inter.mpr
      ⟨(mem_primeSupport_of_ne_zero (ewSeq_ne_zero hi1)).mpr ⟨hT p hpT, hpi⟩, hpT⟩⟩
  have hinf_ep := episode_starts_infinite_of_infinite_covered_and_free hinf_cov hinf_free
  have hinf_gt : {s : ℕ | n₀ < s ∧ StartsTCoveredEpisode T s}.Infinite := by
    have hdiff := hinf_ep.sdiff (Set.finite_le_nat n₀)
    refine hdiff.mono ?_
    rintro s ⟨hs_ep, hs_nle⟩
    exact ⟨Nat.lt_of_not_le hs_nle, hs_ep⟩
  exact hinf_gt (finite_startsTCoveredEpisode_gt_of_isNegSatCutoff hT hcard hcut)

/-- Disjoint eventual covers are impossible: two disjoint finite prime sets cannot both be eventual
prime covers. -/
theorem not_isEventualPrimeCover_and_disjoint {S T : Finset ℕ}
    (hdisj : Disjoint S T) : ¬ (IsEventualPrimeCover S ∧ IsEventualPrimeCover T) := by
  rintro ⟨⟨_, N_S, hcovS⟩, ⟨_, N_T, hcovT⟩⟩
  let M : ℕ := max 2 (max N_S N_T)
  let B : ℕ := max (prefixMax M) ((S ∪ T).sup id)
  obtain ⟨Q, _, hQ_pr⟩ := Nat.exists_infinite_primes (B + 1)
  have hQ_not_S : Q ∉ S := by
    intro hmem
    have hle : Q ≤ (S ∪ T).sup id := Finset.le_sup (f := id) (Finset.mem_union_left T hmem)
    omega
  have hQ_not_T : Q ∉ T := by
    intro hmem
    have hle : Q ≤ (S ∪ T).sup id := Finset.le_sup (f := id) (Finset.mem_union_right S hmem)
    omega
  obtain ⟨n, hn2, hdeb⟩ := exists_debutsAt_of_prime hQ_pr
  have hn_gt_M : M < n := by
    by_contra hle
    have hnM : n ≤ M := Nat.le_of_not_lt hle
    have hle_max : ewSeq n ≤ prefixMax M := ewSeq_le_prefixMax (by omega) hnM
    have hQ_le : Q ≤ ewSeq n := Nat.le_of_dvd (one_le_ewSeq (by omega)) hdeb.2.2
    omega
  have hn3 : 3 ≤ n := by omega
  obtain ⟨b, ⟨hb_pr, _, hbn⟩, _⟩ := exists_prime_eq_mul_of_debutsAt hdeb hn3
  have hb_in : ∀ {U : Finset ℕ}, Q ∉ U →
      (primeSupport (ewSeq n) ∩ U).Nonempty → b ∈ U := by
    intro U hQU ⟨u, hu⟩
    rw [Finset.mem_inter, hbn] at hu
    rcases mem_primeSupport.mp hu.1 with ⟨hu_pr, hu_dvd, _⟩
    have hu_eq : u = b ∨ u = Q := by
      rcases hu_pr.dvd_mul.mp hu_dvd with hub | huQ
      · exact Or.inl ((Nat.dvd_prime hb_pr).mp hub |>.resolve_left hu_pr.ne_one)
      · exact Or.inr ((Nat.dvd_prime hQ_pr).mp huQ |>.resolve_left hu_pr.ne_one)
    rcases hu_eq with rfl | rfl
    · exact hu.2
    · exact absurd hu.2 hQU
  have hbS : b ∈ S := hb_in hQ_not_S (hcovS n (by omega))
  have hbT : b ∈ T := hb_in hQ_not_T (hcovT n (by omega))
  exact Finset.disjoint_left.mp hdisj hbS hbT

/-- Every eligible integer `m ≥ 1` with `ω(m) ≥ 2` occurs in the Enots--Wolley sequence
`ewSeq`. -/
theorem exists_ewSeq_eq_of_mem_eligibleSet {m : ℕ} (hm : m ∈ eligibleSet) :
    ∃ n, 1 ≤ n ∧ ewSeq n = m := by
  by_contra hnot
  push Not at hnot
  let S : Finset ℕ := primeSupport m
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ (mem_primeSupport.mp hp).1
  have hS_card : 2 ≤ S.card := by
    dsimp only [S]
    rw [← omega_eq_card_primeSupport]
    exact hm.2
  have hm_queue : m ∈ exactQueue S := ⟨hm.1, rfl⟩
  have hnsat_S : ¬ IsSaturated S := fun hsat ↦
    let ⟨n, hn1, hneq⟩ := hsat m hm_queue
    hnot n hn1 hneq
  have hcov_S : IsEventualPrimeCover S :=
    isEventualPrimeCover_of_not_isSaturated hS_pr hS_card hnsat_S
  have ⟨_, N_S, hthr⟩ := hcov_S
  let B : ℕ := max (prefixMax N_S) (S.sup id)
  obtain ⟨r, _, hr_pr⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨s, _, hs_pr⟩ := Nat.exists_infinite_primes (r + 1)
  have hrs : r < s := by omega
  have hr_not_S : r ∉ S := fun h ↦ by
    have hle : r ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  have hs_not_S : s ∉ S := fun h ↦ by
    have hle : s ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  let T : Finset ℕ := {r, s}
  have hT_pr : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hr_pr
    · rw [Finset.mem_singleton.mp hp']; exact hs_pr
  have hT_card : 2 ≤ T.card := by
    dsimp only [T]
    rw [Finset.card_pair hrs.ne]
  let u : ℕ := r * s
  have hu_pos : 1 ≤ u := Nat.mul_pos hr_pr.pos hs_pr.pos
  have hu_supp : primeSupport u = T := by
    ext p
    rw [mem_primeSupport_of_ne_zero (by omega), Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp_pr, hp_dvd⟩
      rcases hp_pr.dvd_mul.mp hp_dvd with hpr | hps
      · exact Or.inl ((Nat.dvd_prime hr_pr).mp hpr |>.resolve_left hp_pr.ne_one)
      · exact Or.inr ((Nat.dvd_prime hs_pr).mp hps |>.resolve_left hp_pr.ne_one)
    · rintro (hpr | hps)
      · rw [hpr]
        exact ⟨hr_pr, dvd_mul_right r s⟩
      · rw [hps]
        exact ⟨hs_pr, dvd_mul_left s r⟩
  have hu_not_ew : ∀ n, 1 ≤ n → ewSeq n ≠ u := by
    intro n hn1 hneq
    by_cases hnN : n ≤ N_S
    · have hr_dvd : r ∣ ewSeq n := by rw [hneq]; exact dvd_mul_right r s
      have hr_le : r ≤ ewSeq n := Nat.le_of_dvd (one_le_ewSeq hn1) hr_dvd
      have hew_le : ewSeq n ≤ prefixMax N_S := ewSeq_le_prefixMax hn1 hnN
      omega
    · have hgt : N_S < n := Nat.lt_of_not_le hnN
      obtain ⟨p, hp⟩ := hthr n hgt
      rw [Finset.mem_inter, hneq, hu_supp] at hp
      rcases Finset.mem_insert.mp hp.1 with rfl | hp'
      · exact hr_not_S hp.2
      · rw [Finset.mem_singleton.mp hp'] at hp
        exact hs_not_S hp.2
  have hnsat_T : ¬ IsSaturated T := fun hsat ↦
    let ⟨n, hn1, hneq⟩ := hsat u ⟨hu_pos, hu_supp⟩
    hu_not_ew n hn1 hneq
  have hcov_T : IsEventualPrimeCover T :=
    isEventualPrimeCover_of_not_isSaturated hT_pr hT_card hnsat_T
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_right]
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hr_not_S
    · rw [Finset.mem_singleton.mp hp']; exact hs_not_S
  exact not_isEventualPrimeCover_and_disjoint hdisj ⟨hcov_S, hcov_T⟩

/-- Every finite set `T` of size at least two is saturated (`Sat(T)`). -/
theorem isSaturated_of_two_le_card {T : Finset ℕ} (hcard : 2 ≤ T.card) : IsSaturated T := by
  intro m hm
  have hm_elig : m ∈ eligibleSet := by
    refine ⟨hm.1, ?_⟩
    rw [omega_eq_card_primeSupport, hm.2]
    exact hcard
  exact exists_ewSeq_eq_of_mem_eligibleSet hm_elig

/-- Main surjectivity theorem: the Enots--Wolley sequence `ewSeq` maps the positive integers
`{n ≥ 1}` bijectively onto `{1, 2} ∪ {m ≥ 1 : ω(m) ≥ 2}`. -/
theorem ewSeq_bijOn_eligibleSet :
    Set.BijOn ewSeq (Set.Ici 1) ({1, 2} ∪ eligibleSet) := by
  refine ⟨?_, ewSeq_injective, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · exact Set.mem_union_left _ (by simp [ewSeq_one])
    · exact Set.mem_union_left _ (by simp [ewSeq_two])
    · exact Set.mem_union_right _ (ewSeq_mem_eligibleSet hn3)
  · intro m hm
    rcases hm with (rfl | rfl) | hm_elig
    · exact ⟨1, by simp, ewSeq_one⟩
    · exact ⟨2, by simp, ewSeq_two⟩
    · obtain ⟨n, hn1, hneq⟩ := exists_ewSeq_eq_of_mem_eligibleSet hm_elig
      exact ⟨n, hn1, hneq⟩

/-- Concrete non-vacuity sanity check: `12` occurs in `ewSeq` (on `Set.Ici 1`) while the prime
power `4` is never attained. -/
theorem ewSeq_hits_twelve_and_misses_four :
    (∃ n ∈ Set.Ici 1, ewSeq n = 12) ∧ (∀ n ∈ Set.Ici 1, ewSeq n ≠ 4) := by
  have h12 : (12 : ℕ) ∈ ({1, 2} ∪ eligibleSet : Set ℕ) := by
    refine Set.mem_union_right _ ⟨by norm_num, ?_⟩
    rw [omega_eq_card_primeSupport]
    have hps : primeSupport 12 = {2, 3} := by
      ext p
      rw [mem_primeSupport_of_ne_zero (by norm_num), Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hd⟩
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num] at hd
        rcases hp.dvd_mul.mp hd with h4 | h3
        · exact Or.inl
            ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h4) |>.resolve_left hp.ne_one)
        · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one)
      · rintro (rfl | rfl)
        · exact ⟨Nat.prime_two, by norm_num⟩
        · exact ⟨Nat.prime_three, by norm_num⟩
    rw [hps, Finset.card_pair (by norm_num)]
  have h4 : (4 : ℕ) ∉ ({1, 2} ∪ eligibleSet : Set ℕ) := by
    intro hmem
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_eligibleSet_iff] at hmem
    rcases hmem with (h | h) | ⟨_, hω⟩
    · omega
    · omega
    · rw [omega_eq_card_primeSupport] at hω
      have hps : primeSupport 4 = {2} := by
        ext p
        rw [mem_primeSupport_of_ne_zero (by norm_num), Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hd⟩
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at hd
          exact (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd) |>.resolve_left hp.ne_one
        · rintro rfl
          exact ⟨Nat.prime_two, by norm_num⟩
      rw [hps, Finset.card_singleton] at hω
      omega
  refine ⟨ewSeq_bijOn_eligibleSet.surjOn h12, fun n hn hneq ↦ h4 ?_⟩
  rw [← hneq]
  exact ewSeq_bijOn_eligibleSet.mapsTo hn

end Papers.arxiv_2609_18054
