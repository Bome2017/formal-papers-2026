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
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin

/-!
# Exact-Support Saturation, Target Classes, and Post-Saturation Episode Grammar

Formalizes support-level admissibility, the exact-support queue, saturation and finite-loss
cutoffs, target support classifications (`T`-free, `T`-full, `T`-proper, `T`-covered), covered
episodes and counting functions, proper records, the post-saturation episode grammar, and
eventual prime covers for the Enots--Wolley sequence `ewSeq`.

## Main declarations
- Support admissibility & exact-support queue: `IsSupportLocallyAdmissible`,
  `isLocallyAdmissible_iff_isSupportLocallyAdmissible`, `exactQueue`, `mem_exactQueue_iff`,
  `rad`, `rad_pos_of_prime`, `primeSupport_rad_of_prime`, `rad_mem_exactQueue`,
  `infinite_exactQueue_of_two_le_card`, `IsSaturated`, `isSaturated_def`.
- Exact-support FIFO and finite loss: `lt_of_mem_exactQueue_lt`, `isSaturated_iff_infinite`,
  `IsNegSatCutoff`, `isNegSatCutoff_def`, `IsNegSatCutoff.mono`,
  `exists_negSatCutoff_of_not_isSaturated`.
- Target classes, episodes, counters, and proper records: `IsTFree`, `IsTFull`, `IsTProper`,
  `IsTCovered`, `isTCovered_iff_not_isTFree`, `isTFree_or_isTFull_or_isTProper`,
  `StartsTCoveredEpisode`, `exists_startsTCoveredEpisode_le`, `fullCount`, `properCount`,
  `IsProperRecord`.
- Post-saturation full-return rule and episode grammar: `isTFull_succ_of_isTFree`,
  `isTFull_of_startsTCoveredEpisode_gt`, `isTFree_add_two_of_isTFull`,
  `three_le_of_startsTCoveredEpisode_gt`, `isTFree_or_isTFull_pred_of_isTFull_gt`,
  `isTFull_pred_of_isTProper_gt`, `properCount_sub_le_fullCount_sub`,
  `properCount_le_fullCount_add`, `episode_starts_infinite_of_infinite_covered_and_free`.
- Eventual prime covers: `IsCoverThreshold`, `IsEventualPrimeCover`,
  `isEventualPrimeCover_iff_finite_isTFree`.

## Source correspondence
- `02-basic-dynamics.tex` (Subsection 2.4):
  - Exact-support queue & radical: `exactQueue`, `rad`.
  - `\label{def:saturation}`: `IsSaturated`.
  - `\label{lem:sat-finite-loss}`: `lt_of_mem_exactQueue_lt`, `isSaturated_iff_infinite`,
    `exists_negSatCutoff_of_not_isSaturated`.
  - `\label{def:sat-cutoff}`: `IsNegSatCutoff`, `IsNegSatCutoff.mono`.
  - `\label{def:target-classes}`: `IsTFree`, `IsTFull`, `IsTProper`, `IsTCovered`,
    `StartsTCoveredEpisode`, `fullCount`, `properCount`.
  - `\label{def:proper-record}`: `IsProperRecord`.
  - `\label{lem:post-sat-full-return}`: `isTFull_succ_of_isTFree`,
    `isTFull_of_startsTCoveredEpisode_gt`.
  - `\label{cor:post-sat-episode-grammar}`: `isTFree_or_isTFull_pred_of_isTFull_gt`,
    `isTFull_pred_of_isTProper_gt`, `properCount_sub_le_fullCount_sub`.
  - `\label{def:eventual-cover}`: `IsCoverThreshold`, `IsEventualPrimeCover`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18054

section SupportAdmissibilityAndQueue

/-- Support-level local Enots--Wolley admissibility of a prime-support set `T` after
`(prev, twoPrev)`: `T` overlaps `primeSupport prev`, is disjoint from `primeSupport twoPrev`,
and contains a prime absent from `primeSupport prev`. -/
def IsSupportLocallyAdmissible (prev twoPrev : ℕ) (T : Finset ℕ) : Prop :=
  (T ∩ primeSupport prev).Nonempty ∧ Disjoint T (primeSupport twoPrev) ∧
    (T \ primeSupport prev).Nonempty

/-- Definitional unfolding of `IsSupportLocallyAdmissible`. -/
theorem isSupportLocallyAdmissible_def (prev twoPrev : ℕ) (T : Finset ℕ) :
    IsSupportLocallyAdmissible prev twoPrev T ↔
      (T ∩ primeSupport prev).Nonempty ∧ Disjoint T (primeSupport twoPrev) ∧
        (T \ primeSupport prev).Nonempty :=
  Iff.rfl

/-- Decidability of `IsSupportLocallyAdmissible`. -/
instance instDecidableIsSupportLocallyAdmissible (prev twoPrev : ℕ) (T : Finset ℕ) :
    Decidable (IsSupportLocallyAdmissible prev twoPrev T) :=
  inferInstanceAs
    (Decidable ((T ∩ primeSupport prev).Nonempty ∧ Disjoint T (primeSupport twoPrev) ∧
      (T \ primeSupport prev).Nonempty))

/-- An integer `m` with `primeSupport m = T` is locally admissible after `(prev, twoPrev)` if and
only if the support `T` is support-locally admissible after `(prev, twoPrev)`. -/
theorem isLocallyAdmissible_iff_isSupportLocallyAdmissible {prev twoPrev m : ℕ} {T : Finset ℕ}
    (h : primeSupport m = T) :
    IsLocallyAdmissible prev twoPrev m ↔ IsSupportLocallyAdmissible prev twoPrev T := by
  rw [isLocallyAdmissible_def, isSupportLocallyAdmissible_def, isOverlap_def,
    isLagTwoDisjoint_def, isNovel_def, h]

/-- The exact-support queue `{m ≥ 1 : primeSupport m = T}` of positive integers having exact
prime support `T`. -/
def exactQueue (T : Finset ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ primeSupport m = T}

/-- Definitional unfolding of `exactQueue`. -/
theorem exactQueue_def (T : Finset ℕ) :
    exactQueue T = {m : ℕ | 1 ≤ m ∧ primeSupport m = T} :=
  rfl

/-- Membership characterization for `exactQueue`. -/
@[simp]
theorem mem_exactQueue_iff {T : Finset ℕ} {m : ℕ} :
    m ∈ exactQueue T ↔ 1 ≤ m ∧ primeSupport m = T :=
  Iff.rfl

/-- The radical `rad T = ∏ t ∈ T, t` of a finite set of natural numbers `T`. -/
def rad (T : Finset ℕ) : ℕ :=
  ∏ t ∈ T, t

/-- Definitional unfolding of `rad`. -/
theorem rad_def (T : Finset ℕ) : rad T = ∏ t ∈ T, t :=
  rfl

/-- If every element of `T` is prime, then `rad T` is positive. -/
theorem rad_pos_of_prime {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) : 0 < rad T :=
  Finset.prod_pos fun t ht ↦ (hT t ht).pos

/-- If every element of `T` is prime, then `1 ≤ rad T`. -/
theorem one_le_rad_of_prime {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) : 1 ≤ rad T :=
  rad_pos_of_prime hT

/-- If `T` is a nonempty finite set of primes, then `2 ≤ rad T`. -/
theorem two_le_rad_of_nonempty {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (hne : T.Nonempty) :
    2 ≤ rad T := by
  rcases hne with ⟨p, hp⟩
  have hp_dvd : p ∣ rad T := Finset.dvd_prod_of_mem _ hp
  have hp_le : p ≤ rad T := Nat.le_of_dvd (rad_pos_of_prime hT) hp_dvd
  have h2_le : 2 ≤ p := (hT p hp).two_le
  omega

private theorem prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ ∏ t ∈ s, t ↔ ∃ t ∈ s, p ∣ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_insert_self a s, ha⟩)
      (fun ⟨t, ht, hpt⟩ ↦ ⟨t, Finset.mem_insert_of_mem ht, hpt⟩),
      fun ⟨t, ht, hpt⟩ ↦ (Finset.mem_insert.mp ht).elim (fun h ↦ Or.inl (h ▸ hpt))
        (fun ht' ↦ Or.inr ⟨t, ht', hpt⟩)⟩

/-- If every element of `T` is prime, then `primeSupport (rad T) = T`. -/
theorem primeSupport_rad_of_prime {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) :
    primeSupport (rad T) = T := by
  have hpos : rad T ≠ 0 := (rad_pos_of_prime hT).ne'
  ext p
  rw [mem_primeSupport_of_ne_zero hpos, rad_def]
  constructor
  · rintro ⟨hp, hdvd⟩
    obtain ⟨t, ht, hpt⟩ := (prime_dvd_finset_prod_iff hp T).mp hdvd
    rwa [(Nat.dvd_prime (hT t ht)).mp hpt |>.resolve_left hp.ne_one]
  · intro hp
    exact ⟨hT p hp, Finset.dvd_prod_of_mem _ hp⟩

/-- If every element of `T` is prime, then `rad T` belongs to `exactQueue T`. -/
theorem rad_mem_exactQueue {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) : rad T ∈ exactQueue T :=
  ⟨one_le_rad_of_prime hT, primeSupport_rad_of_prime hT⟩

/-- For any positive integer `m` and finite set of primes `T`, `rad T ∣ m` if and only if
`T ⊆ primeSupport m`. -/
theorem rad_dvd_iff_subset_primeSupport {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {m : ℕ}
    (hm : m ≠ 0) : rad T ∣ m ↔ T ⊆ primeSupport m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rad_def]
  | insert a s has ih =>
    have hT_a : a.Prime := hT a (Finset.mem_insert_self a s)
    have hT_s : ∀ t ∈ s, t.Prime := fun t ht ↦ hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime a (rad s) := by
      rw [hT_a.coprime_iff_not_dvd, rad_def]
      intro hdvd
      obtain ⟨t, ht, hat⟩ := (prime_dvd_finset_prod_iff hT_a s).mp hdvd
      have heq : a = t := (Nat.dvd_prime (hT_s t ht)).mp hat |>.resolve_left hT_a.ne_one
      exact has (heq ▸ ht)
    have hmul : a * rad s ∣ m ↔ a ∣ m ∧ rad s ∣ m :=
      ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [rad_def, Finset.prod_insert has, ← rad_def, hmul, ih hT_s, Finset.insert_subset_iff,
      mem_primeSupport_of_ne_zero hm]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hT_a, h1⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2⟩⟩

/-- Every positive power `(rad T) ^ (k + 1)` of a finite prime set's radical lies in
`exactQueue T`. -/
theorem rad_pow_succ_mem_exactQueue {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (k : ℕ) :
    (rad T) ^ (k + 1) ∈ exactQueue T := by
  have hpos : 1 ≤ (rad T) ^ (k + 1) := Nat.one_le_pow _ _ (rad_pos_of_prime hT)
  refine ⟨hpos, ?_⟩
  rw [primeSupport_def, Nat.primeFactors_pow (rad T) (Nat.succ_ne_zero k), ← primeSupport_def,
    primeSupport_rad_of_prime hT]

/-- For a nonempty finite set `T` of primes, the exact-support queue `exactQueue T` is
infinite. -/
theorem infinite_exactQueue_of_nonempty {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (hne : T.Nonempty) :
    (exactQueue T).Infinite := by
  have h2 : 1 < rad T := by
    have := two_le_rad_of_nonempty hT hne
    omega
  have hinj : Function.Injective (fun k : ℕ ↦ (rad T) ^ (k + 1)) := by
    have hmono : StrictMono (fun k : ℕ ↦ (rad T) ^ (k + 1)) := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      exact Nat.pow_lt_pow_right h2 (Nat.lt_succ_self (k + 1))
    exact hmono.injective
  exact Set.infinite_of_injective_forall_mem hinj fun k ↦ rad_pow_succ_mem_exactQueue hT k

/-- For a finite set `T` of at least two primes, the exact-support queue `exactQueue T` is
infinite. -/
theorem infinite_exactQueue_of_two_le_card {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) : (exactQueue T).Infinite :=
  infinite_exactQueue_of_nonempty hT (Finset.card_pos.mp (by omega))

/-- Saturation predicate `Sat(T)`: every integer with exact prime support `T` occurs in `ewSeq`. -/
def IsSaturated (T : Finset ℕ) : Prop :=
  ∀ m ∈ exactQueue T, ∃ n, 1 ≤ n ∧ ewSeq n = m

/-- Definitional unfolding of `IsSaturated`. -/
theorem isSaturated_def (T : Finset ℕ) :
    IsSaturated T ↔ ∀ m ∈ exactQueue T, ∃ n, 1 ≤ n ∧ ewSeq n = m :=
  Iff.rfl

end SupportAdmissibilityAndQueue

section SaturationAndFiniteLoss

private theorem card_primeSupport_ewSeq_le_one {i : ℕ} (hi : i < 3) :
    (primeSupport (ewSeq i)).card ≤ 1 := by
  have h2 : primeSupport 2 = {2} := by
    ext p
    rw [mem_primeSupport_of_ne_zero (by norm_num), Finset.mem_singleton]
    exact ⟨fun ⟨hp, hd⟩ ↦ (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one,
      fun h ↦ h.symm ▸ ⟨Nat.prime_two, dvd_refl 2⟩⟩
  have hi2 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi2 with rfl | rfl | rfl
  · simp [primeSupport_def]
  · simp [ewSeq_one, primeSupport_def]
  · simp [ewSeq_two, h2]

/-- If `2 ≤ T.card` and `ewSeq i ∈ exactQueue T`, then `3 ≤ i`. -/
theorem three_le_of_mem_exactQueue_ewSeq {T : Finset ℕ} (hcard : 2 ≤ T.card) {i : ℕ}
    (hi : ewSeq i ∈ exactQueue T) : 3 ≤ i := by
  have hcard_i : 2 ≤ (primeSupport (ewSeq i)).card := by
    rw [hi.2]
    exact hcard
  by_contra hi3
  have := card_primeSupport_ewSeq_le_one (Nat.lt_of_not_le hi3)
  omega

/-- Selected members of `exactQueue T` (for `2 ≤ T.card`) occur in strictly increasing numerical
order. -/
theorem lt_of_mem_exactQueue_lt {T : Finset ℕ} (hcard : 2 ≤ T.card)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hi : ewSeq i ∈ exactQueue T)
    (hj : ewSeq j ∈ exactQueue T) : ewSeq i < ewSeq j := by
  have hi3 : 3 ≤ i := three_le_of_mem_exactQueue_ewSeq hcard hi
  have hj1 : 1 ≤ j := by omega
  have hadm_i : IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) (ewSeq i) :=
    ewSeq_isLocallyAdmissible hi3
  have hsupp : primeSupport (ewSeq i) = primeSupport (ewSeq j) := hi.2.trans hj.2.symm
  have hadm_j : IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) (ewSeq j) :=
    (isLocallyAdmissible_congr hsupp).mp hadm_i
  have hunused : ∀ k, 1 ≤ k → k < i → ewSeq k ≠ ewSeq j := by
    intro k hk1 hki heq
    have := ewSeq_injective hk1 hj1 heq
    omega
  have hle : ewSeq i ≤ ewSeq j := ewSeq_le_of_isLocallyAdmissible hi3 hunused hadm_j
  have hne : ewSeq i ≠ ewSeq j := by
    intro heq
    have := ewSeq_injective hi1 hj1 heq
    omega
  exact lt_of_le_of_ne hle hne

/-- A finite set `T` of at least two primes is saturated if and only if `ewSeq` selects members of
`exactQueue T` infinitely often. -/
theorem isSaturated_iff_infinite {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) (hcard : 2 ≤ T.card) :
    IsSaturated T ↔ { n : ℕ | 1 ≤ n ∧ ewSeq n ∈ exactQueue T }.Infinite := by
  constructor
  · intro hsat hfin
    have hsub : exactQueue T ⊆ ewSeq '' { n : ℕ | 1 ≤ n ∧ ewSeq n ∈ exactQueue T } := by
      intro m hm
      obtain ⟨n, hn1, rfl⟩ := hsat m hm
      exact ⟨n, ⟨hn1, hm⟩, rfl⟩
    exact infinite_exactQueue_of_two_le_card hT hcard ((hfin.image ewSeq).subset hsub)
  · intro hinf m hm
    by_contra hnone
    push Not at hnone
    obtain ⟨N₀, hN₀⟩ := eventually_not_isLocallyAdmissible_of_not_mem_range hnone
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (max 2 N₀)
    have hn3 : 3 ≤ n := by omega
    have hadm_n : IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) (ewSeq n) :=
      ewSeq_isLocallyAdmissible hn3
    have hsupp : primeSupport (ewSeq n) = primeSupport m := hn_mem.2.2.trans hm.2.symm
    have hadm_m : IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m :=
      (isLocallyAdmissible_congr hsupp).mp hadm_n
    exact hN₀ n (by omega) hadm_m

/-- A `¬Sat`-cutoff `n₀` for `T`: an index `n₀ ≥ 1` after which `T` is never support-locally
admissible. -/
def IsNegSatCutoff (T : Finset ℕ) (n₀ : ℕ) : Prop :=
  1 ≤ n₀ ∧ ∀ n, n₀ < n → ¬ IsSupportLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) T

/-- Definitional unfolding of `IsNegSatCutoff`. -/
theorem isNegSatCutoff_def (T : Finset ℕ) (n₀ : ℕ) :
    IsNegSatCutoff T n₀ ↔
      1 ≤ n₀ ∧ ∀ n, n₀ < n → ¬ IsSupportLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) T :=
  Iff.rfl

/-- Every index at least a `¬Sat`-cutoff is again a `¬Sat`-cutoff. -/
theorem IsNegSatCutoff.mono {T : Finset ℕ} {n₀ n₁ : ℕ} (h : IsNegSatCutoff T n₀)
    (hle : n₀ ≤ n₁) : IsNegSatCutoff T n₁ :=
  ⟨le_trans h.1 hle, fun n hn ↦ h.2 n (lt_of_le_of_lt hle hn)⟩

/-- After a `¬Sat`-cutoff for a target set of cardinality at least `2`, no selected term belongs
to `exactQueue T`. -/
theorem not_mem_exactQueue_of_isNegSatCutoff {T : Finset ℕ} (hcard : 2 ≤ T.card) {n₀ n : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hn : n₀ < n) : ewSeq n ∉ exactQueue T := by
  intro hmem
  have hn3 : 3 ≤ n := three_le_of_mem_exactQueue_ewSeq hcard hmem
  have hadm := (isLocallyAdmissible_iff_isSupportLocallyAdmissible hmem.2).mp
    (ewSeq_isLocallyAdmissible hn3)
  exact hcut.2 n hn hadm

/-- If saturation fails for a finite set `T`, then a `¬Sat`-cutoff for `T` exists. -/
theorem exists_negSatCutoff_of_not_isSaturated {T : Finset ℕ}
    (hnsat : ¬ IsSaturated T) : ∃ n₀, IsNegSatCutoff T n₀ := by
  rw [isSaturated_def] at hnsat
  push Not at hnsat
  obtain ⟨m, hm, hnot⟩ := hnsat
  obtain ⟨N₀, hN₀⟩ := eventually_not_isLocallyAdmissible_of_not_mem_range hnot
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun n hn hadm ↦ ?_⟩
  have hgt : N₀ < n := lt_of_le_of_lt (le_max_right 1 N₀) hn
  exact hN₀ n hgt ((isLocallyAdmissible_iff_isSupportLocallyAdmissible hm.2).mpr hadm)

end SaturationAndFiniteLoss

section TargetClassesAndEpisodes

/-- `m` is `T`-free if `primeSupport m` is disjoint from `T`. -/
def IsTFree (T : Finset ℕ) (m : ℕ) : Prop :=
  Disjoint (primeSupport m) T

/-- Definitional unfolding of `IsTFree`. -/
theorem isTFree_def (T : Finset ℕ) (m : ℕ) :
    IsTFree T m ↔ Disjoint (primeSupport m) T :=
  Iff.rfl

/-- Elementwise characterization of `IsTFree`. -/
theorem isTFree_iff {T : Finset ℕ} {m : ℕ} :
    IsTFree T m ↔ ∀ p ∈ primeSupport m, p ∉ T :=
  Finset.disjoint_left

/-- Decidability of `IsTFree`. -/
instance instDecidableIsTFree (T : Finset ℕ) (m : ℕ) : Decidable (IsTFree T m) :=
  inferInstanceAs (Decidable (Disjoint (primeSupport m) T))

/-- `m` is `T`-full if `T ⊆ primeSupport m`. -/
def IsTFull (T : Finset ℕ) (m : ℕ) : Prop :=
  T ⊆ primeSupport m

/-- Definitional unfolding of `IsTFull`. -/
theorem isTFull_def (T : Finset ℕ) (m : ℕ) :
    IsTFull T m ↔ T ⊆ primeSupport m :=
  Iff.rfl

/-- Decidability of `IsTFull`. -/
instance instDecidableIsTFull (T : Finset ℕ) (m : ℕ) : Decidable (IsTFull T m) :=
  inferInstanceAs (Decidable (T ⊆ primeSupport m))

/-- `m` is `T`-proper if `primeSupport m ∩ T` is nonempty and does not contain all of `T`. -/
def IsTProper (T : Finset ℕ) (m : ℕ) : Prop :=
  (primeSupport m ∩ T).Nonempty ∧ ¬ T ⊆ primeSupport m

/-- Definitional unfolding of `IsTProper`. -/
theorem isTProper_def (T : Finset ℕ) (m : ℕ) :
    IsTProper T m ↔ (primeSupport m ∩ T).Nonempty ∧ ¬ T ⊆ primeSupport m :=
  Iff.rfl

/-- Decidability of `IsTProper`. -/
instance instDecidableIsTProper (T : Finset ℕ) (m : ℕ) : Decidable (IsTProper T m) :=
  inferInstanceAs (Decidable ((primeSupport m ∩ T).Nonempty ∧ ¬ T ⊆ primeSupport m))

/-- `m` is `T`-covered if it is either `T`-full or `T`-proper. -/
def IsTCovered (T : Finset ℕ) (m : ℕ) : Prop :=
  IsTFull T m ∨ IsTProper T m

/-- Definitional unfolding of `IsTCovered`. -/
theorem isTCovered_def (T : Finset ℕ) (m : ℕ) :
    IsTCovered T m ↔ IsTFull T m ∨ IsTProper T m :=
  Iff.rfl

/-- Decidability of `IsTCovered`. -/
instance instDecidableIsTCovered (T : Finset ℕ) (m : ℕ) : Decidable (IsTCovered T m) :=
  inferInstanceAs (Decidable (IsTFull T m ∨ IsTProper T m))

/-- For a nonempty set `T`, `m` is `T`-covered if and only if `primeSupport m ∩ T` is
nonempty. -/
theorem isTCovered_iff_inter_nonempty {T : Finset ℕ} (hT : T.Nonempty) (m : ℕ) :
    IsTCovered T m ↔ (primeSupport m ∩ T).Nonempty := by
  constructor
  · rintro (hfull | hprop)
    · rcases hT with ⟨p, hp⟩
      exact ⟨p, Finset.mem_inter.mpr ⟨hfull hp, hp⟩⟩
    · exact hprop.1
  · intro hinter
    by_cases hsub : T ⊆ primeSupport m
    · exact Or.inl hsub
    · exact Or.inr ⟨hinter, hsub⟩

/-- For a nonempty set `T`, `m` is `T`-covered if and only if `m` is not `T`-free. -/
theorem isTCovered_iff_not_isTFree {T : Finset ℕ} (hT : T.Nonempty) (m : ℕ) :
    IsTCovered T m ↔ ¬ IsTFree T m := by
  rw [isTCovered_iff_inter_nonempty hT m, isTFree_def, Finset.not_disjoint_iff_nonempty_inter]

/-- For a nonempty set `T`, `m` is `T`-free if and only if `m` is not `T`-covered. -/
theorem isTFree_iff_not_isTCovered {T : Finset ℕ} (hT : T.Nonempty) (m : ℕ) :
    IsTFree T m ↔ ¬ IsTCovered T m := by
  rw [isTCovered_iff_not_isTFree hT m, not_not]

/-- Every natural number `m` is `T`-free, `T`-full, or `T`-proper. -/
theorem isTFree_or_isTFull_or_isTProper (T : Finset ℕ) (m : ℕ) :
    IsTFree T m ∨ IsTFull T m ∨ IsTProper T m := by
  by_cases hdisj : Disjoint (primeSupport m) T
  · exact Or.inl hdisj
  · rw [Finset.not_disjoint_iff_nonempty_inter] at hdisj
    by_cases hsub : T ⊆ primeSupport m
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr ⟨hdisj, hsub⟩)

/-- Every natural number `m` is either `T`-free or `T`-covered. -/
theorem isTFree_or_isTCovered (T : Finset ℕ) (m : ℕ) : IsTFree T m ∨ IsTCovered T m := by
  rcases isTFree_or_isTFull_or_isTProper T m with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- For a nonempty set `T`, a `T`-free number cannot be `T`-full. -/
theorem not_isTFull_of_isTFree {T : Finset ℕ} (hT : T.Nonempty) {m : ℕ} (h : IsTFree T m) :
    ¬ IsTFull T m := by
  intro hfull
  rcases hT with ⟨p, hp⟩
  exact Finset.disjoint_left.mp h (hfull hp) hp

/-- For a nonempty set `T`, a `T`-full number cannot be `T`-free. -/
theorem not_isTFree_of_isTFull {T : Finset ℕ} (hT : T.Nonempty) {m : ℕ} (h : IsTFull T m) :
    ¬ IsTFree T m :=
  fun hfree ↦ not_isTFull_of_isTFree hT hfree h

/-- A `T`-free number cannot be `T`-proper. -/
theorem not_isTProper_of_isTFree {T : Finset ℕ} {m : ℕ} (h : IsTFree T m) :
    ¬ IsTProper T m := by
  intro hprop
  rcases hprop.1 with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  exact Finset.disjoint_left.mp h hp.1 hp.2

/-- A `T`-proper number cannot be `T`-free. -/
theorem not_isTFree_of_isTProper {T : Finset ℕ} {m : ℕ} (h : IsTProper T m) :
    ¬ IsTFree T m :=
  fun hfree ↦ not_isTProper_of_isTFree hfree h

/-- A `T`-full number cannot be `T`-proper. -/
theorem not_isTProper_of_isTFull {T : Finset ℕ} {m : ℕ} (h : IsTFull T m) :
    ¬ IsTProper T m :=
  fun hprop ↦ hprop.2 h

/-- A `T`-proper number cannot be `T`-full. -/
theorem not_isTFull_of_isTProper {T : Finset ℕ} {m : ℕ} (h : IsTProper T m) :
    ¬ IsTFull T m :=
  fun hfull ↦ h.2 hfull

/-- For a nonempty set `T`, a `T`-free number cannot be `T`-covered. -/
theorem not_isTCovered_of_isTFree {T : Finset ℕ} (hT : T.Nonempty) {m : ℕ} (h : IsTFree T m) :
    ¬ IsTCovered T m :=
  (isTFree_iff_not_isTCovered hT m).mp h

/-- `0` is `T`-free for every `T`. -/
theorem isTFree_zero (T : Finset ℕ) : IsTFree T 0 := by
  simp [IsTFree, primeSupport_def]

/-- `1` is `T`-free for every `T`. -/
theorem isTFree_one (T : Finset ℕ) : IsTFree T 1 := by
  simp [IsTFree, primeSupport_def]

/-- The initial term `ewSeq 1 = 1` is `T`-free for every `T`. -/
theorem isTFree_ewSeq_one (T : Finset ℕ) : IsTFree T (ewSeq 1) := by
  rw [ewSeq_one]
  exact isTFree_one T

/-- Every `T`-full number for a nonempty `T` is at least `2`. -/
theorem two_le_of_isTFull {T : Finset ℕ} (hT : T.Nonempty) {m : ℕ} (hm : IsTFull T m) : 2 ≤ m := by
  by_contra hm2
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hT with ⟨p, hp⟩
  have hmem := hm hp
  rcases hm01 with rfl | rfl <;> simp [primeSupport_def] at hmem

/-- Every `T`-full term `ewSeq i` for a nonempty `T` has index `2 ≤ i`. -/
theorem two_le_of_isTFull_ewSeq {T : Finset ℕ} (hT : T.Nonempty) {i : ℕ}
    (hi : IsTFull T (ewSeq i)) : 2 ≤ i := by
  have h2 : 2 ≤ ewSeq i := two_le_of_isTFull hT hi
  by_contra hi2
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · simp at h2
  · simp [ewSeq_one] at h2

/-- If `2 ≤ T.card` and `ewSeq i` is `T`-full, then `3 ≤ i`. -/
theorem three_le_of_isTFull_ewSeq {T : Finset ℕ} (hcard : 2 ≤ T.card) {i : ℕ}
    (hi : IsTFull T (ewSeq i)) : 3 ≤ i := by
  have hcard_i : 2 ≤ (primeSupport (ewSeq i)).card := le_trans hcard (Finset.card_le_card hi)
  by_contra hi3
  have := card_primeSupport_ewSeq_le_one (Nat.lt_of_not_le hi3)
  omega

/-- Every `T`-proper number is at least `2`. -/
theorem two_le_of_isTProper {T : Finset ℕ} {m : ℕ} (hm : IsTProper T m) : 2 ≤ m := by
  by_contra hm2
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm.1 with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  have hmem := hp.1
  rcases hm01 with rfl | rfl <;> simp [primeSupport_def] at hmem

/-- Every `T`-proper term `ewSeq i` has index `2 ≤ i`. -/
theorem two_le_of_isTProper_ewSeq {T : Finset ℕ} {i : ℕ} (hi : IsTProper T (ewSeq i)) : 2 ≤ i := by
  have h2 : 2 ≤ ewSeq i := two_le_of_isTProper hi
  by_contra hi2
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · simp at h2
  · simp [ewSeq_one] at h2

/-- For a positive integer `m` and finite prime set `T`, `m` is `T`-full if and only if
`rad T ∣ m`. -/
theorem isTFull_iff_rad_dvd {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {m : ℕ} (hm : m ≠ 0) :
    IsTFull T m ↔ rad T ∣ m :=
  (rad_dvd_iff_subset_primeSupport hT hm).symm

/-- Index `i` starts a `T`-covered episode if `2 ≤ i`, `ewSeq (i - 1)` is `T`-free, and
`ewSeq i` is `T`-covered. -/
def StartsTCoveredEpisode (T : Finset ℕ) (i : ℕ) : Prop :=
  2 ≤ i ∧ IsTFree T (ewSeq (i - 1)) ∧ IsTCovered T (ewSeq i)

/-- Definitional unfolding of `StartsTCoveredEpisode`. -/
theorem startsTCoveredEpisode_def (T : Finset ℕ) (i : ℕ) :
    StartsTCoveredEpisode T i ↔ 2 ≤ i ∧ IsTFree T (ewSeq (i - 1)) ∧ IsTCovered T (ewSeq i) :=
  Iff.rfl

/-- Decidability of `StartsTCoveredEpisode`. -/
noncomputable instance instDecidableStartsTCoveredEpisode (T : Finset ℕ) (i : ℕ) :
    Decidable (StartsTCoveredEpisode T i) :=
  inferInstanceAs (Decidable (2 ≤ i ∧ IsTFree T (ewSeq (i - 1)) ∧ IsTCovered T (ewSeq i)))

/-- Every `T`-covered term `ewSeq j` (with `1 ≤ j` and `T` nonempty) belongs to a `T`-covered
block beginning at some episode start `i` with `2 ≤ i ≤ j`. -/
theorem exists_startsTCoveredEpisode_le {T : Finset ℕ} (hT : T.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    (hcov : IsTCovered T (ewSeq j)) :
    ∃ i, 2 ≤ i ∧ i ≤ j ∧ StartsTCoveredEpisode T i ∧
      ∀ k, i ≤ k → k ≤ j → IsTCovered T (ewSeq k) := by
  let s : Finset ℕ := (Finset.Icc 1 j).filter (fun k ↦ IsTFree T (ewSeq k))
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, isTFree_ewSeq_one T⟩⟩
  let r := s.max' hs_ne
  have hr_mem : r ∈ s := s.max'_mem hs_ne
  have hr_icc : 1 ≤ r ∧ r ≤ j := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
  have hr_free : IsTFree T (ewSeq r) := (Finset.mem_filter.mp hr_mem).2
  have hr_ne_j : r ≠ j := by
    intro heq
    rw [heq] at hr_free
    exact not_isTCovered_of_isTFree hT hr_free hcov
  have hi_le : r + 1 ≤ j := by omega
  have hblock : ∀ k, r + 1 ≤ k → k ≤ j → IsTCovered T (ewSeq k) := by
    intro k hk1 hk2
    by_contra hncov
    have hk_free : IsTFree T (ewSeq k) := (isTFree_iff_not_isTCovered hT _).mpr hncov
    have hk_mem : k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hk2⟩, hk_free⟩
    have hle : k ≤ r := s.le_max' k hk_mem
    omega
  refine ⟨r + 1, by omega, hi_le, ⟨by omega, ?_, hblock (r + 1) le_rfl hi_le⟩, hblock⟩
  simpa using hr_free

private theorem card_filter_Icc_succ (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((Finset.Icc 1 (N + 1)).filter p).card =
      ((Finset.Icc 1 N).filter p).card + if p (N + 1) then 1 else 0 := by
  have hdisj : Disjoint (Finset.Icc 1 N) {N + 1} := by
    rw [Finset.disjoint_singleton_right]
    intro h
    have := (Finset.mem_Icc.mp h).2
    omega
  have hunion : Finset.Icc 1 (N + 1) = Finset.Icc 1 N ∪ {N + 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_singleton]
  congr 1
  split_ifs <;> simp

private theorem card_filter_Icc_sub (p : ℕ → Prop) [DecidablePred p] {m N : ℕ} (hmN : m ≤ N) :
    ((Finset.Icc 1 N).filter p).card - ((Finset.Icc 1 m).filter p).card =
      ((Finset.Ioc m N).filter p).card := by
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxm := (Finset.mem_Icc.mp hx1).2
    have hmx := (Finset.mem_Ioc.mp hx2).1
    omega
  have hunion : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Ioc m N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  omega

/-- `fullCount T N` (`F_N`): number of indices `1 ≤ i ≤ N` such that `ewSeq i` is `T`-full. -/
noncomputable def fullCount (T : Finset ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i ↦ IsTFull T (ewSeq i))).card

/-- Definitional unfolding of `fullCount`. -/
theorem fullCount_def (T : Finset ℕ) (N : ℕ) :
    fullCount T N = ((Finset.Icc 1 N).filter (fun i ↦ IsTFull T (ewSeq i))).card :=
  rfl

/-- `fullCount T 0 = 0`. -/
@[simp]
theorem fullCount_zero (T : Finset ℕ) : fullCount T 0 = 0 := by
  simp [fullCount_def]

/-- `fullCount T` is monotone in `N`. -/
theorem fullCount_mono (T : Finset ℕ) : Monotone (fullCount T) := by
  intro a b hab
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))

/-- Step identity for `fullCount`. -/
theorem fullCount_succ (T : Finset ℕ) (N : ℕ) :
    fullCount T (N + 1) = fullCount T N + if IsTFull T (ewSeq (N + 1)) then 1 else 0 :=
  card_filter_Icc_succ (fun i ↦ IsTFull T (ewSeq i)) N

/-- Difference of `fullCount` values as the filtered cardinality on `(m, N]`. -/
theorem fullCount_sub_eq_card_Ioc (T : Finset ℕ) {m N : ℕ} (hmN : m ≤ N) :
    fullCount T N - fullCount T m =
      ((Finset.Ioc m N).filter (fun i ↦ IsTFull T (ewSeq i))).card :=
  card_filter_Icc_sub (fun i ↦ IsTFull T (ewSeq i)) hmN

/-- `properCount T N` (`P_N`): number of indices `1 ≤ i ≤ N` such that `ewSeq i` is
`T`-proper. -/
noncomputable def properCount (T : Finset ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).card

/-- Definitional unfolding of `properCount`. -/
theorem properCount_def (T : Finset ℕ) (N : ℕ) :
    properCount T N = ((Finset.Icc 1 N).filter (fun i ↦ IsTProper T (ewSeq i))).card :=
  rfl

/-- `properCount T 0 = 0`. -/
@[simp]
theorem properCount_zero (T : Finset ℕ) : properCount T 0 = 0 := by
  simp [properCount_def]

/-- `properCount T` is monotone in `N`. -/
theorem properCount_mono (T : Finset ℕ) : Monotone (properCount T) := by
  intro a b hab
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))

/-- Step identity for `properCount`. -/
theorem properCount_succ (T : Finset ℕ) (N : ℕ) :
    properCount T (N + 1) = properCount T N + if IsTProper T (ewSeq (N + 1)) then 1 else 0 :=
  card_filter_Icc_succ (fun i ↦ IsTProper T (ewSeq i)) N

/-- Difference of `properCount` values as the filtered cardinality on `(m, N]`. -/
theorem properCount_sub_eq_card_Ioc (T : Finset ℕ) {m N : ℕ} (hmN : m ≤ N) :
    properCount T N - properCount T m =
      ((Finset.Ioc m N).filter (fun i ↦ IsTProper T (ewSeq i))).card :=
  card_filter_Icc_sub (fun i ↦ IsTProper T (ewSeq i)) hmN

/-- Index `N` is a proper record for `T` if `1 ≤ N`, `ewSeq N` is `T`-proper, and `ewSeq N`
strictly exceeds every earlier `T`-proper term `ewSeq i` (`1 ≤ i < N`). -/
def IsProperRecord (T : Finset ℕ) (N : ℕ) : Prop :=
  1 ≤ N ∧ IsTProper T (ewSeq N) ∧ ∀ i, 1 ≤ i → i < N → IsTProper T (ewSeq i) → ewSeq i < ewSeq N

/-- Definitional unfolding of `IsProperRecord`. -/
theorem isProperRecord_def (T : Finset ℕ) (N : ℕ) :
    IsProperRecord T N ↔
      1 ≤ N ∧ IsTProper T (ewSeq N) ∧
        ∀ i, 1 ≤ i → i < N → IsTProper T (ewSeq i) → ewSeq i < ewSeq N :=
  Iff.rfl

/-- Decidability of `IsProperRecord`. -/
noncomputable instance instDecidableIsProperRecord (T : Finset ℕ) (N : ℕ) :
    Decidable (IsProperRecord T N) := by
  refine decidable_of_iff
    (1 ≤ N ∧ IsTProper T (ewSeq N) ∧
      ∀ i < N, 1 ≤ i → IsTProper T (ewSeq i) → ewSeq i < ewSeq N) ?_
  simp only [isProperRecord_def, and_congr_right_iff]
  intro _ _
  exact ⟨fun h i hi1 hiN ↦ h i hiN hi1, fun h i hiN hi1 ↦ h i hi1 hiN⟩

end TargetClassesAndEpisodes

section PostSatEpisodeGrammar

/-- Full-return rule: after a `¬Sat`-cutoff `n₀`, if `ewSeq n` (`n ≥ n₀`) is `T`-free and
`ewSeq (n + 1)` is `T`-covered, then `ewSeq (n + 1)` must be `T`-full. -/
theorem isTFull_succ_of_isTFree {T : Finset ℕ} {n₀ n : ℕ} (hcut : IsNegSatCutoff T n₀)
    (hn : n₀ ≤ n) (hfree : IsTFree T (ewSeq n)) (hcov : IsTCovered T (ewSeq (n + 1))) :
    IsTFull T (ewSeq (n + 1)) := by
  rcases hcov with hfull | hprop
  · exact hfull
  · exfalso
    have hadm : IsSupportLocallyAdmissible (ewSeq (n + 1)) (ewSeq n) T := by
      refine ⟨?_, hfree.symm, Finset.sdiff_nonempty.mpr hprop.2⟩
      rw [Finset.inter_comm]
      exact hprop.1
    have hgt : n₀ < n + 2 := by omega
    have := hcut.2 (n + 2) hgt
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at this
    exact this hadm

/-- Every `T`-covered episode starting strictly after a `¬Sat`-cutoff begins with a `T`-full
term. -/
theorem isTFull_of_startsTCoveredEpisode_gt {T : Finset ℕ} {n₀ s : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hstart : StartsTCoveredEpisode T s) (hgt : n₀ < s) :
    IsTFull T (ewSeq s) := by
  have hs1 : s - 1 + 1 = s := by have := hstart.1; omega
  have hfull := isTFull_succ_of_isTFree hcut (by omega : n₀ ≤ s - 1)
    hstart.2.1 (hs1 ▸ hstart.2.2)
  rwa [hs1] at hfull

/-- Two steps after any `T`-full term `ewSeq s` (`1 ≤ s`), lag-two disjointness forces
`ewSeq (s + 2)` to be `T`-free. -/
theorem isTFree_add_two_of_isTFull {T : Finset ℕ} {s : ℕ} (hs : 1 ≤ s)
    (hfull : IsTFull T (ewSeq s)) : IsTFree T (ewSeq (s + 2)) := by
  have hlag := (ewSeq_isLocallyAdmissible (by omega : 3 ≤ s + 2)).2.1
  rw [isLagTwoDisjoint_def, show s + 2 - 2 = s by omega] at hlag
  exact hlag.mono_right hfull

/-- Any `T`-covered episode start strictly after a `¬Sat`-cutoff satisfies `3 ≤ s`. -/
theorem three_le_of_startsTCoveredEpisode_gt {T : Finset ℕ} (hcard : 2 ≤ T.card) {n₀ s : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hstart : StartsTCoveredEpisode T s) (hgt : n₀ < s) :
    3 ≤ s :=
  three_le_of_isTFull_ewSeq hcard (isTFull_of_startsTCoveredEpisode_gt hcut hstart hgt)

private theorem post_sat_episode_automaton {T : Finset ℕ} {n₀ m : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1) (hstart : StartsTCoveredEpisode T (m + 1))
    (k : ℕ) :
    IsTFree T (ewSeq (m + 1 + k)) ∨
      (IsTFull T (ewSeq (m + 1 + k)) ∧ IsTFree T (ewSeq (m + k))) ∨
      (1 ≤ m + k ∧ IsTCovered T (ewSeq (m + 1 + k)) ∧
        IsTFull T (ewSeq (m + k)) ∧ IsTFree T (ewSeq (m + k - 1))) := by
  have hm1 : 1 ≤ m := by have := hstart.1; omega
  induction k with
  | zero =>
    have hfull : IsTFull T (ewSeq (m + 1)) :=
      isTFull_of_startsTCoveredEpisode_gt hcut hstart hm
    exact Or.inr (Or.inl ⟨hfull, by simpa using hstart.2.1⟩)
  | succ k ih =>
    rcases ih with hfree | ⟨hfull, hfree_prev⟩ | ⟨hm_k, _, hfull_prev, _⟩
    · rcases isTFree_or_isTCovered T (ewSeq (m + 1 + (k + 1))) with hfree' | hcov'
      · exact Or.inl hfree'
      · have hfull' : IsTFull T (ewSeq (m + 1 + (k + 1))) := by
          rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega] at hcov' ⊢
          exact isTFull_succ_of_isTFree hcut (by omega) hfree hcov'
        refine Or.inr (Or.inl ⟨hfull', ?_⟩)
        rw [show m + (k + 1) = m + 1 + k by omega]
        exact hfree
    · rcases isTFree_or_isTCovered T (ewSeq (m + 1 + (k + 1))) with hfree' | hcov'
      · exact Or.inl hfree'
      · refine Or.inr (Or.inr ⟨by omega, hcov', ?_, ?_⟩)
        · rw [show m + (k + 1) = m + 1 + k by omega]
          exact hfull
        · rw [show m + (k + 1) - 1 = m + k by omega]
          exact hfree_prev
    · have hfree' : IsTFree T (ewSeq (m + 1 + (k + 1))) := by
        rw [show m + 1 + (k + 1) = (m + k) + 2 by omega]
        exact isTFree_add_two_of_isTFull hm_k hfull_prev
      exact Or.inl hfree'

/-- After the post-cutoff episode start `m + 1`, every `T`-full term `ewSeq i` (`m < i`)
has index `3 ≤ i` and has predecessor `ewSeq (i - 1)` either `T`-free or `T`-full. -/
theorem isTFree_or_isTFull_pred_of_isTFull_gt {T : Finset ℕ} (hcard : 2 ≤ T.card) {n₀ m i : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1) (hstart : StartsTCoveredEpisode T (m + 1))
    (hi : m < i) (hfull : IsTFull T (ewSeq i)) :
    3 ≤ i ∧ (IsTFree T (ewSeq (i - 1)) ∨ IsTFull T (ewSeq (i - 1))) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨three_le_of_isTFull_ewSeq hcard hfull, ?_⟩
  let k := i - (m + 1)
  have hk : m + 1 + k = i := by omega
  have hk1 : m + k = i - 1 := by omega
  rcases post_sat_episode_automaton hcut hm hstart k with
    hfree | ⟨_, hfree_prev⟩ | ⟨_, _, hfull_prev, _⟩
  · rw [hk] at hfree
    exact absurd hfree (not_isTFree_of_isTFull hne hfull)
  · left
    rwa [← hk1]
  · right
    rwa [← hk1]

/-- After the post-cutoff episode start `m + 1`, every `T`-proper term `ewSeq i` (`m < i`)
satisfies `m + 2 ≤ i`, has `T`-full predecessor `ewSeq (i - 1)`, and has `T`-free lag-two
predecessor `ewSeq (i - 2)`. -/
theorem isTFull_pred_of_isTProper_gt {T : Finset ℕ} {n₀ m i : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1) (hstart : StartsTCoveredEpisode T (m + 1))
    (hi : m < i) (hprop : IsTProper T (ewSeq i)) :
    m + 2 ≤ i ∧ IsTFull T (ewSeq (i - 1)) ∧ IsTFree T (ewSeq (i - 2)) := by
  have hne : T.Nonempty := by
    rcases hprop.1 with ⟨q, hq⟩
    exact ⟨q, (Finset.mem_inter.mp hq).2⟩
  let k := i - (m + 1)
  have hk : m + 1 + k = i := by omega
  have hk1 : m + k = i - 1 := by omega
  have hk2 : m + k - 1 = i - 2 := by omega
  rcases post_sat_episode_automaton hcut hm hstart k with
    hfree | ⟨hfull, _⟩ | ⟨_, _, hfull_prev, hfree_two⟩
  · rw [hk] at hfree
    exact absurd hfree (not_isTFree_of_isTProper hprop)
  · rw [hk] at hfull
    exact absurd hfull (not_isTFull_of_isTProper hprop)
  · rw [hk1] at hfull_prev
    rw [hk2] at hfree_two
    have him1 : i ≠ m + 1 := by
      rintro rfl
      have hfree_m : IsTFree T (ewSeq m) := by simpa using hstart.2.1
      rw [show m + 1 - 1 = m by omega] at hfull_prev
      exact not_isTFull_of_isTFree hne hfree_m hfull_prev
    exact ⟨by omega, hfull_prev, hfree_two⟩

/-- Post-cutoff episode-count bound: for every `N ≥ m`, the number of `T`-proper terms in
`(m, N]` is at most the number of `T`-full terms in `(m, N]`. -/
theorem properCount_sub_le_fullCount_sub {T : Finset ℕ} {n₀ m N : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1) (hstart : StartsTCoveredEpisode T (m + 1))
    (hN : m ≤ N) :
    properCount T N - properCount T m ≤ fullCount T N - fullCount T m := by
  rw [properCount_sub_eq_card_Ioc T hN, fullCount_sub_eq_card_Ioc T hN]
  refine Finset.card_le_card_of_injOn (fun i ↦ i - 1) ?_ ?_
  · intro i hi
    rcases Finset.mem_coe.mp hi |> Finset.mem_filter.mp with ⟨hi_ioc, hi_prop⟩
    rcases Finset.mem_Ioc.mp hi_ioc with ⟨hmi, hiN⟩
    have hpred := isTFull_pred_of_isTProper_gt hcut hm hstart hmi hi_prop
    have h1 : m < i - 1 := by have := hpred.1; omega
    have h2 : i - 1 ≤ N := by omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hpred.2.1⟩)
  · intro i₁ hi₁ i₂ hi₂ heq
    have hi1_m : m < i₁ :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).1).1
    have hi2_m : m < i₂ :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).1).1
    dsimp only at heq
    omega

/-- Global upper bound `P_N ≤ F_N + P_m` for every `N : ℕ` after a post-cutoff episode start
`m + 1`. -/
theorem properCount_le_fullCount_add {T : Finset ℕ} {n₀ m N : ℕ}
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1) (hstart : StartsTCoveredEpisode T (m + 1)) :
    properCount T N ≤ fullCount T N + properCount T m := by
  by_cases hN : m ≤ N
  · have hsub := properCount_sub_le_fullCount_sub hcut hm hstart hN
    have hmonoP : properCount T m ≤ properCount T N := properCount_mono T hN
    have hmonoF : fullCount T m ≤ fullCount T N := fullCount_mono T hN
    omega
  · have hle : N ≤ m := by omega
    have hmonoP : properCount T N ≤ properCount T m := properCount_mono T hle
    omega

/-- If infinitely many terms of `ewSeq` are `T`-covered and infinitely many terms are `T`-free,
then infinitely many `T`-covered episodes begin in `ewSeq`. -/
theorem episode_starts_infinite_of_infinite_covered_and_free {T : Finset ℕ}
    (hcov : {i : ℕ | 1 ≤ i ∧ IsTCovered T (ewSeq i)}.Infinite)
    (hfree : {i : ℕ | 1 ≤ i ∧ IsTFree T (ewSeq i)}.Infinite) :
    {s : ℕ | StartsTCoveredEpisode T s}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨r, ⟨hr1, hr_free⟩, hr_gt⟩ := hfree.exists_gt (max 1 N)
  obtain ⟨j, ⟨_, hj_cov⟩, hj_gt⟩ := hcov.exists_gt r
  let s : Finset ℕ := (Finset.Ico r j).filter (fun k ↦ IsTFree T (ewSeq k))
  have hs_ne : s.Nonempty := ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl, hj_gt⟩, hr_free⟩⟩
  let u := s.max' hs_ne
  have hu_mem : u ∈ s := s.max'_mem hs_ne
  have hu_ico : r ≤ u ∧ u < j := Finset.mem_Ico.mp (Finset.mem_filter.mp hu_mem).1
  have hu_free : IsTFree T (ewSeq u) := (Finset.mem_filter.mp hu_mem).2
  have hu1_cov : IsTCovered T (ewSeq (u + 1)) := by
    by_cases heq : u + 1 = j
    · rwa [heq]
    · have hlt : u + 1 < j := by omega
      have hnot_free : ¬ IsTFree T (ewSeq (u + 1)) := by
        intro hfree1
        have hmem1 : u + 1 ∈ s := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hfree1⟩
        have hle := s.le_max' (u + 1) hmem1
        omega
      rcases isTFree_or_isTCovered T (ewSeq (u + 1)) with h | h
      · exact absurd h hnot_free
      · exact h
  refine ⟨u + 1, ⟨by omega, ?_, hu1_cov⟩, by omega⟩
  simpa using hu_free

end PostSatEpisodeGrammar

section EventualPrimeCover

/-- `N_S` is a cover threshold for `S` if every `ewSeq n` with `n > N_S` shares a prime divisor
with `S`. -/
def IsCoverThreshold (S : Finset ℕ) (N_S : ℕ) : Prop :=
  ∀ n, N_S < n → (primeSupport (ewSeq n) ∩ S).Nonempty

/-- Definitional unfolding of `IsCoverThreshold`. -/
theorem isCoverThreshold_def (S : Finset ℕ) (N_S : ℕ) :
    IsCoverThreshold S N_S ↔ ∀ n, N_S < n → (primeSupport (ewSeq n) ∩ S).Nonempty :=
  Iff.rfl

/-- Every index at least a cover threshold is again a cover threshold. -/
theorem IsCoverThreshold.mono {S : Finset ℕ} {N₁ N₂ : ℕ} (h : IsCoverThreshold S N₁)
    (hle : N₁ ≤ N₂) : IsCoverThreshold S N₂ :=
  fun n hn ↦ h n (lt_of_le_of_lt hle hn)

/-- `IsCoverThreshold S N_S` holds if and only if no `ewSeq n` with `n > N_S` is `S`-free. -/
theorem isCoverThreshold_iff_not_isTFree (S : Finset ℕ) (N_S : ℕ) :
    IsCoverThreshold S N_S ↔ ∀ n, N_S < n → ¬ IsTFree S (ewSeq n) := by
  simp only [isCoverThreshold_def, isTFree_def, Finset.not_disjoint_iff_nonempty_inter]

/-- For a nonempty set `S`, `IsCoverThreshold S N_S` holds if and only if every `ewSeq n` with
`n > N_S` is `S`-covered. -/
theorem isCoverThreshold_iff_isTCovered {S : Finset ℕ} (hS : S.Nonempty) (N_S : ℕ) :
    IsCoverThreshold S N_S ↔ ∀ n, N_S < n → IsTCovered S (ewSeq n) := by
  simp only [isCoverThreshold_iff_not_isTFree, isTCovered_iff_not_isTFree hS]

/-- A finite set `S` of primes is an eventual prime cover if there exists a cover threshold
`N_S` after which every term of `ewSeq` shares a prime factor with `S`. -/
def IsEventualPrimeCover (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime) ∧ ∃ N_S, IsCoverThreshold S N_S

/-- Definitional unfolding of `IsEventualPrimeCover`. -/
theorem isEventualPrimeCover_def (S : Finset ℕ) :
    IsEventualPrimeCover S ↔ (∀ p ∈ S, p.Prime) ∧ ∃ N_S, IsCoverThreshold S N_S :=
  Iff.rfl

/-- A finite set `S` is an eventual prime cover if and only if `S` consists of primes and only
finitely many indices `n ≥ 1` are `S`-free. -/
theorem isEventualPrimeCover_iff_finite_isTFree (S : Finset ℕ) :
    IsEventualPrimeCover S ↔
      (∀ p ∈ S, p.Prime) ∧ {n : ℕ | 1 ≤ n ∧ IsTFree S (ewSeq n)}.Finite := by
  rw [isEventualPrimeCover_def, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨N_S, hN⟩
    refine (Set.finite_le_nat N_S).subset ?_
    intro n hn
    by_contra hlt
    exact (isCoverThreshold_iff_not_isTFree S N_S).mp hN n (Nat.lt_of_not_le hlt) hn.2
  · intro hfin
    obtain ⟨N_S, hN⟩ := hfin.bddAbove
    refine ⟨N_S, (isCoverThreshold_iff_not_isTFree S N_S).mpr fun n hn hfree ↦ ?_⟩
    have hmem : n ∈ {k : ℕ | 1 ≤ k ∧ IsTFree S (ewSeq k)} := ⟨by omega, hfree⟩
    have hle : n ≤ N_S := hN hmem
    omega

end EventualPrimeCover

end Papers.arxiv_2609_18054
