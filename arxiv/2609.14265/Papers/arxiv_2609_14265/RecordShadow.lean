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

public import Papers.arxiv_2609_14265.ProperEnvelope

/-!
# Proper-Value Records and the Record Shadow

Global proper-value records after a tail cutoff, the local free--full--proper episode structure
and blocker conditions at a record, the proper-record shadow set and count, automatic novelty of
shadow candidates, the opening proper count, and the record necessary inequality for
`EnotsWolley.enotsWolleyCapped` in `arXiv:2609.14265`.

## Main declarations

- Proper-value records and local episode structure:
  `EnotsWolley.IsProperRecord`, `EnotsWolley.isProperRecord_def`,
  `EnotsWolley.isProperRecord_iff`, `EnotsWolley.exists_isProperRecord_gt`,
  `EnotsWolley.properRecord_local_structure`,
  `EnotsWolley.runningProperMax_eq_of_isProperRecord`.
- Proper-record shadow:
  `EnotsWolley.recordShadowSet`, `EnotsWolley.recordShadowSet_def`,
  `EnotsWolley.recordShadowCount`, `EnotsWolley.recordShadowCount_def`,
  `EnotsWolley.mem_recordShadowSet_iff`, `EnotsWolley.recordShadowSet_le_one`,
  `EnotsWolley.recordShadowCount_le_one`, `EnotsWolley.recordShadowCount_mono`.
- Automatic novelty at a proper record:
  `EnotsWolley.exists_lt_eq_of_mem_recordShadowSet`.
- Opening proper count and record necessary inequality:
  `EnotsWolley.openingProperCount`, `EnotsWolley.openingProperCount_def`,
  `EnotsWolley.recordShadowCount_le_openingProperCount_add_properTailCount`,
  `EnotsWolley.recordShadowCount_sub_fullPopulation_le_int`,
  `EnotsWolley.recordShadowCount_sub_fullPopulation_le`.

## Source correspondence

- `04-record-shadow.tex` (`\label{sec:record-shadow}`,
  `lines 1–104`): global proper-value records and local blocker conditions
  (`\eqref{eq:blocker-conditions}`), proper-record shadow `\mathcal{R}_{K,T}(H; B)` and
  `R_{K,T}(H; B)` (`\eqref{eq:record-shadow-set}`), automatic novelty, opening proper count
  `C_T` and shadow-versus-proper count
  bound (`\eqref{eq:shadow-vs-proper-count}`), and record necessary inequality
  (`\eqref{eq:record-necessary}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace EnotsWolley

/-! ### Proper-value records and local blocker structure -/

/-- Predicate expressing that `n > n₀` is a global `T`-proper value record for
`enotsWolleyCapped K`: `enotsWolleyCapped K n` is `T`-proper and strictly exceeds
`enotsWolleyCapped K i` for every earlier `T`-proper index `i < n`. -/
def IsProperRecord (K : ℕ) (T : Finset ℕ) (n₀ n : ℕ) : Prop :=
  n₀ < n ∧ IsProperTerm K T n ∧
    ∀ i < n, IsProperTerm K T i → enotsWolleyCapped K i < enotsWolleyCapped K n

/-- Definitional expansion of `IsProperRecord`. -/
theorem isProperRecord_def (K : ℕ) (T : Finset ℕ) (n₀ n : ℕ) :
    IsProperRecord K T n₀ n =
      (n₀ < n ∧ IsProperTerm K T n ∧
        ∀ i < n, IsProperTerm K T i → enotsWolleyCapped K i < enotsWolleyCapped K n) :=
  rfl

/-- Characterization of `IsProperRecord`. -/
@[simp, grind =]
theorem isProperRecord_iff {K : ℕ} {T : Finset ℕ} {n₀ n : ℕ} :
    IsProperRecord K T n₀ n ↔
      n₀ < n ∧ IsProperTerm K T n ∧
        ∀ i < n, IsProperTerm K T i → enotsWolleyCapped K i < enotsWolleyCapped K n :=
  Iff.rfl

/-- For `K ≥ 2`, an allowed support `T`, and a tail cutoff `n₀`, there exist global `T`-proper
value records `n > n₀` with arbitrarily large value `enotsWolleyCapped K n > B`. -/
theorem exists_isProperRecord_gt {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} (hT : IsAllowedSupport K T)
    {n₀ : ℕ} (hcut : IsTailCutoff K T n₀) :
    ∀ B : ℕ, ∃ n, IsProperRecord K T n₀ n ∧ B < enotsWolleyCapped K n := by
  intro B
  obtain ⟨n, hn_gt, hn_prop, hB_lt, hmax⟩ := exists_proper_record_gt hK hT hcut B
  exact ⟨n, isProperRecord_iff.mpr ⟨hn_gt, hn_prop, hmax⟩, hB_lt⟩

/-- Local episode and blocker structure at a `T`-proper value record `n`: for `K ≥ 2` and a tail
cutoff `n₀`, `n - 2 ≥ n₀` is `T`-free, `n - 1` is `T`-full, and the two-back blocker support
`B = (enotsWolleyCapped K (n - 2)).primeFactors` is a set of primes disjoint from `T` with
`B.card ≤ K`. -/
theorem properRecord_local_structure {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} {n₀ n : ℕ}
    (hcut : IsTailCutoff K T n₀) (hrec : IsProperRecord K T n₀ n) :
    let B := (enotsWolleyCapped K (n - 2)).primeFactors
    n₀ ≤ n - 2 ∧ IsFreeTerm K T (n - 2) ∧ IsFullTerm K T (n - 1) ∧
      Disjoint B T ∧ B.card ≤ K ∧ (∀ p ∈ B, p.Prime) := by
  rcases isProperRecord_iff.mp hrec with ⟨hn₀, hprop, _⟩
  obtain ⟨hn1_gt, _, hn1_full, hn2_free, _⟩ := isProperTerm_episode hK hcut hn₀ hprop
  exact ⟨by omega, hn2_free, hn1_full, isFreeTerm_iff.mp hn2_free,
    primeFactors_enotsWolleyCapped_card_le hK (n - 2), fun _ hp ↦ Nat.prime_of_mem_primeFactors hp⟩

/-- At a `T`-proper value record `n > n₀`, `runningProperMax K T n` equals
`enotsWolleyCapped K n`. -/
theorem runningProperMax_eq_of_isProperRecord {K : ℕ} {T : Finset ℕ} {n₀ n : ℕ}
    (hrec : IsProperRecord K T n₀ n) :
    runningProperMax K T n = enotsWolleyCapped K n := by
  rcases isProperRecord_iff.mp hrec with ⟨_, hprop, hmax⟩
  exact runningProperMax_eq_of_isProper_record hprop hmax

/-! ### Proper-record shadow -/

/-- The proper-record shadow `\mathcal{R}_{K,T}(H; B)`: positive integers `m < H` with exactly
`K` distinct prime factors, containing exactly one prime from `T`, and avoiding every prime in
`B`. -/
noncomputable def recordShadowSet (K : ℕ) (T : Finset ℕ) (H : ℝ) (B : Finset ℕ) : Finset ℕ :=
  (Finset.Ico 1 ⌈H⌉₊).filter
    (fun m ↦ ArithmeticFunction.cardDistinctFactors m = K ∧ (m.primeFactors ∩ T).card = 1 ∧
      Disjoint m.primeFactors B)

/-- Definitional expansion of `recordShadowSet`. -/
theorem recordShadowSet_def (K : ℕ) (T : Finset ℕ) (H : ℝ) (B : Finset ℕ) :
    recordShadowSet K T H B =
      (Finset.Ico 1 ⌈H⌉₊).filter
        (fun m ↦ ArithmeticFunction.cardDistinctFactors m = K ∧ (m.primeFactors ∩ T).card = 1 ∧
          Disjoint m.primeFactors B) :=
  rfl

/-- Cardinality `R_{K,T}(H; B)` of the proper-record shadow `recordShadowSet K T H B`. -/
noncomputable def recordShadowCount (K : ℕ) (T : Finset ℕ) (H : ℝ) (B : Finset ℕ) : ℕ :=
  (recordShadowSet K T H B).card

/-- Definitional expansion of `recordShadowCount`. -/
theorem recordShadowCount_def (K : ℕ) (T : Finset ℕ) (H : ℝ) (B : Finset ℕ) :
    recordShadowCount K T H B = (recordShadowSet K T H B).card :=
  rfl

/-- Membership characterization for `recordShadowSet K T H B`. -/
@[simp, grind =]
theorem mem_recordShadowSet_iff {K : ℕ} {T : Finset ℕ} {H : ℝ} {B : Finset ℕ} {m : ℕ} :
    m ∈ recordShadowSet K T H B ↔
      1 ≤ m ∧ (m : ℝ) < H ∧ ArithmeticFunction.cardDistinctFactors m = K ∧
        (m.primeFactors ∩ T).card = 1 ∧ Disjoint m.primeFactors B := by
  rw [recordShadowSet_def]
  simp [Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil, and_assoc]

/-- When `H ≤ 1`, `recordShadowSet K T H B = ∅`. -/
@[simp, grind =]
theorem recordShadowSet_le_one {K : ℕ} {T : Finset ℕ} {H : ℝ} {B : Finset ℕ} (hH : H ≤ 1) :
    recordShadowSet K T H B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rcases mem_recordShadowSet_iff.mp hm with ⟨hm1, hm_lt, _⟩
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith

/-- When `H ≤ 1`, `recordShadowCount K T H B = 0`. -/
@[simp, grind =]
theorem recordShadowCount_le_one {K : ℕ} {T : Finset ℕ} {H : ℝ} {B : Finset ℕ} (hH : H ≤ 1) :
    recordShadowCount K T H B = 0 := by
  simp [recordShadowCount_def, recordShadowSet_le_one hH]

/-- Monotonicity of `recordShadowCount K T · B` in the height threshold `H`. -/
theorem recordShadowCount_mono {K : ℕ} {T : Finset ℕ} {B : Finset ℕ} {X Y : ℝ} (hXY : X ≤ Y) :
    recordShadowCount K T X B ≤ recordShadowCount K T Y B := by
  rw [recordShadowCount_def, recordShadowCount_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_recordShadowSet_iff] at hm ⊢
  exact ⟨hm.1, lt_of_lt_of_le hm.2.1 hXY, hm.2.2⟩

/-! ### Automatic novelty at a proper record -/

/-- Automatic novelty at a proper record: for `K ≥ 2`, an allowed support `T`, a tail cutoff
`n₀`, and a global `T`-proper record `n > n₀`, every integer `m` in the record shadow at height
`enotsWolleyCapped K n` with blocker `(enotsWolleyCapped K (n - 2)).primeFactors` was selected at
an earlier index `i < n` and is `T`-proper. -/
theorem exists_lt_eq_of_mem_recordShadowSet {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀)
    (hrec : IsProperRecord K T n₀ n) :
    ∀ m ∈ recordShadowSet K T (enotsWolleyCapped K n : ℝ)
        (enotsWolleyCapped K (n - 2)).primeFactors,
      ∃ i < n, enotsWolleyCapped K i = m ∧ IsProperTerm K T i := by
  intro m hm
  rcases mem_recordShadowSet_iff.mp hm with ⟨hm1, hm_lt_real, hm_rank_eq, hm_inter, hm_disj⟩
  have hm_lt : m < enotsWolleyCapped K n := by exact_mod_cast hm_lt_real
  have hT_card : 2 ≤ T.card := (isAllowedSupport_iff.mp hT).2.1
  have hn₀2 : 2 ≤ n₀ := (isTailCutoff_iff.mp hcut).1
  obtain ⟨hn₀_le, _, hn1_full, _⟩ := properRecord_local_structure hK hcut hrec
  have hn2 : 2 ≤ n := by omega
  have hm_rank : m ∈ allowedRankSet K :=
    mem_allowedRankSet.mpr ⟨hm1, by omega, by omega⟩
  have hm_card : m.primeFactors.card = K := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact hm_rank_eq
  have hm_inter_ne : (m.primeFactors ∩ T).Nonempty := Finset.card_pos.mp (by omega)
  have hm_not_sub_T : ¬ T ⊆ m.primeFactors := by
    intro hsub
    have hinter_eq : m.primeFactors ∩ T = T := Finset.inter_eq_right.mpr hsub
    have hcard_eq : T.card = 1 := by rw [← hinter_eq, hm_inter]
    omega
  have hn1_sub : T ⊆ (enotsWolleyCapped K (n - 1)).primeFactors := isFullTerm_iff.mp hn1_full
  have hm_adm : IsLocallyAdmissibleAt K n m.primeFactors := by
    refine isLocallyAdmissibleAt_iff.mpr (isLocallyAdmissibleSupport_iff.mpr
      ⟨isAllowedSupport_primeFactors_of_mem_allowedRankSet hm_rank, ?_, hm_disj, ?_⟩)
    · obtain ⟨t, ht⟩ := hm_inter_ne
      rw [Finset.mem_inter] at ht
      exact ⟨t, Finset.mem_inter.mpr ⟨ht.1, hn1_sub ht.2⟩⟩
    · rw [Finset.sdiff_nonempty]
      intro hsub
      have hcard_le : (enotsWolleyCapped K (n - 1)).primeFactors.card ≤ K :=
        primeFactors_enotsWolleyCapped_card_le hK (n - 1)
      have heq_supp : m.primeFactors = (enotsWolleyCapped K (n - 1)).primeFactors :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hm_not_sub_T (heq_supp ▸ hn1_sub)
  obtain ⟨i, hi_lt, hi_eq⟩ := exists_lt_eq_of_lt_enotsWolleyCapped hK hn2 hm_lt hm_rank hm_adm
  refine ⟨i, hi_lt, hi_eq, isProperTerm_iff.mpr ?_⟩
  rw [hi_eq]
  exact ⟨hm_inter_ne, hm_not_sub_T⟩

/-! ### Opening proper count and record necessary inequality -/

/-- Number of `T`-proper terms among indices `i ≤ n₀` in the opening segment (`C_T`). -/
noncomputable def openingProperCount (K : ℕ) (T : Finset ℕ) (n₀ : ℕ) : ℕ := by
  classical exact ((Finset.range (n₀ + 1)).filter (fun i ↦ IsProperTerm K T i)).card

/-- Definitional expansion of `openingProperCount`. -/
theorem openingProperCount_def (K : ℕ) (T : Finset ℕ) (n₀ : ℕ) :
    openingProperCount K T n₀ =
      by classical exact ((Finset.range (n₀ + 1)).filter (fun i ↦ IsProperTerm K T i)).card :=
  rfl

/-- For `K ≥ 2`, an allowed support `T`, a tail cutoff `n₀`, and a global `T`-proper record
`n > n₀`, the record shadow count at height `enotsWolleyCapped K n` with blocker
`(enotsWolleyCapped K (n - 2)).primeFactors` is at most
`openingProperCount K T n₀ + properTailCount K T n₀ n`. -/
theorem recordShadowCount_le_openingProperCount_add_properTailCount {K : ℕ} (hK : 2 ≤ K)
    {T : Finset ℕ} (hT : IsAllowedSupport K T) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀)
    (hrec : IsProperRecord K T n₀ n) :
    recordShadowCount K T (enotsWolleyCapped K n : ℝ)
        (enotsWolleyCapped K (n - 2)).primeFactors ≤
      openingProperCount K T n₀ + properTailCount K T n₀ n := by
  classical
  rw [recordShadowCount_def, openingProperCount_def, properTailCount_def]
  let S₀ : Finset ℕ := (Finset.range (n₀ + 1)).filter (fun i ↦ IsProperTerm K T i)
  let S₁ : Finset ℕ := (Finset.Ioc n₀ n).filter (fun i ↦ IsProperTerm K T i)
  have hsub :
      recordShadowSet K T (enotsWolleyCapped K n : ℝ)
          (enotsWolleyCapped K (n - 2)).primeFactors ⊆
        (S₀ ∪ S₁).image (enotsWolleyCapped K) := by
    intro m hm
    obtain ⟨i, hi_lt, hi_eq, hi_prop⟩ :=
      exists_lt_eq_of_mem_recordShadowSet hK hT hcut hrec m hm
    refine Finset.mem_image.mpr ⟨i, Finset.mem_union.mpr ?_, hi_eq⟩
    by_cases hi_le : i ≤ n₀
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_prop⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hi_prop⟩)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hi0 hi1
    omega
  calc
    (recordShadowSet K T (enotsWolleyCapped K n : ℝ)
        (enotsWolleyCapped K (n - 2)).primeFactors).card
      ≤ ((S₀ ∪ S₁).image (enotsWolleyCapped K)).card := Finset.card_le_card hsub
    _ ≤ (S₀ ∪ S₁).card := Finset.card_image_le
    _ = S₀.card + S₁.card := Finset.card_union_of_disjoint hdisj

/-- Record necessary inequality (`ℤ` form): for `K ≥ 2`, an allowed support `T`, a tail cutoff
`n₀`, and a global `T`-proper record `n > n₀`, the difference between the record shadow count at
height `H = enotsWolleyCapped K n` and the full population up to `(min T) * H` is at most the
fixed opening proper count `openingProperCount K T n₀`. -/
theorem recordShadowCount_sub_fullPopulation_le_int {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀)
    (hrec : IsProperRecord K T n₀ n) :
    (recordShadowCount K T (enotsWolleyCapped K n : ℝ)
        (enotsWolleyCapped K (n - 2)).primeFactors : ℤ) -
      (fullPopulation K T
        ((T.min' (Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)) : ℝ) *
          (enotsWolleyCapped K n : ℝ)) : ℤ) ≤
      (openingProperCount K T n₀ : ℤ) := by
  have h1 := recordShadowCount_le_openingProperCount_add_properTailCount hK hT hcut hrec
  have h2 := properTailCount_le_fullTailCount hK hcut n
  have h3 := fullTailCount_le_fullPopulation (N := n) hK hT hcut
  rw [runningProperMax_eq_of_isProperRecord hrec] at h3
  omega

/-- Record necessary inequality (`ℝ` form): for `K ≥ 2`, an allowed support `T`, a tail cutoff
`n₀`, and a global `T`-proper record `n > n₀`, the difference between the record shadow count at
height `H = enotsWolleyCapped K n` and the full population up to `(min T) * H` is at most the
fixed opening proper count `openingProperCount K T n₀`. -/
theorem recordShadowCount_sub_fullPopulation_le {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) {n₀ n : ℕ} (hcut : IsTailCutoff K T n₀)
    (hrec : IsProperRecord K T n₀ n) :
    (recordShadowCount K T (enotsWolleyCapped K n : ℝ)
        (enotsWolleyCapped K (n - 2)).primeFactors : ℝ) -
      (fullPopulation K T
        ((T.min' (Finset.card_pos.mp (by have := (isAllowedSupport_iff.mp hT).2.1; omega)) : ℝ) *
          (enotsWolleyCapped K n : ℝ)) : ℝ) ≤
      (openingProperCount K T n₀ : ℝ) := by
  exact_mod_cast recordShadowCount_sub_fullPopulation_le_int hK hT hcut hrec

end EnotsWolley
