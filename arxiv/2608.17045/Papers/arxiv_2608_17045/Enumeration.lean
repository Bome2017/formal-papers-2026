module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17045.Basic

/-!
# Complete Profile-Minimum Record Enumeration and the First Static Overlap Counterexample

This module formalizes the complete profile-minimum scan for highly composite numbers below an
arbitrary bound, the certified finite record enumeration establishing the first consecutive highly
composite counterexample to the static half-gcd conjecture (together with the certified $B = 10^6$
record census), and the full geodesic-capacity anatomy of that first counterexample from Marco
Mantovanelli, *Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive Highly
Composite Numbers* (`arXiv:2608.17045`).

## Main declarations

- **Profile-minimum record enumeration**:
  `IsValidProfile`, `profileNat`, `profileDiv`, `profileNat_pos`, `injOn_profileNat`,
  `card_divisors_profileNat`, `gcd_profileNat`, `card_divisors_gcd_profileNat`,
  `deletionDist_profileNat`, `hcnProfile`, `boundedProfiles`, `leastProfileForDiv`,
  `retainedProfileMinima`, `filterStrictIncreasesAux`, `profileMinimumScan`,
  `pairwise_lt_profileMinimumScan`, `isChain_lt_profileMinimumScan`,
  `sortedLT_profileMinimumScan`, `mem_profileMinimumScan_iff`, `profileMinimumScan_complete`.
- **First failure of the static half-gcd bound and $B = 10^6$ census**:
  `firstGcdFailH`, `firstGcdFailH'`, `firstGcdFailH_eq`, `firstGcdFailH'_eq`,
  `card_divisors_firstGcdFailH`, `card_divisors_firstGcdFailH'`,
  `card_divisors_gcd_firstGcdFail`, `gcd_ratio_firstGcdFail`, `gcd_ratio_firstGcdFail_lt_half`,
  `isConsecutiveHCN_firstGcdFail`, `first_half_gcd_counterexample`,
  `length_profileMinimumScan_million`, `half_le_gcd_ratio_up_to_million`,
  `exists_gcd_ratio_eq_half_up_to_million`, `length_profileMinimumScan_firstGcdFailH'`.
- **Anatomy of the first static counterexample**:
  `gcd_firstGcdFail`, `gcd_firstGcdFail_eq`, `div_gcd_firstGcdFailH'`, `div_gcd_firstGcdFailH`,
  `deletionDist_firstGcdFail`, `insertionDist_firstGcdFail`, `geodesicLength_firstGcdFail`,
  `firstGcdFailOptimalPath`, `isAdmissibleGeodesic_firstGcdFailOptimalPath`,
  `map_card_divisors_firstGcdFailOptimalPath`, `geodesicCap_firstGcdFailOptimalPath`,
  `optimalGeodesicCap_firstGcdFail`, `betaGeo_firstGcdFail`, `half_lt_betaGeo_firstGcdFail`.

## Source correspondence

- Section 1 of
  `hcn_transition_geometry.tex`.
- Section 3: `\label{prop:first-half-gcd-counterexample}`, and the $B = 10^6$ row of
  `\label{tab:gcd-stress}`.
- Section 8.1: `\label{lem:enumeration-completeness}` and
  `\label{eq:enumerated-profiles}`.
- Appendix A: `\label{eq:first-example-gC}`, and `\label{eq:first-example-capacity}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Non-Increasing Prime-Exponent Profiles -/

/-- A finite prime-exponent list `a = [a_1, ..., a_k]` is a valid non-increasing positive exponent
profile if `a_1 ≥ a_2 ≥ ... ≥ a_k` and every entry satisfies `1 ≤ e` (including `a = []`). -/
def IsValidProfile (a : List ℕ) : Prop :=
  a.IsChain (· ≥ ·) ∧ ∀ e ∈ a, 1 ≤ e

theorem isValidProfile_def (a : List ℕ) :
    IsValidProfile a = (a.IsChain (· ≥ ·) ∧ ∀ e ∈ a, 1 ≤ e) := rfl

@[simp, grind =] theorem isValidProfile_iff {a : List ℕ} :
    IsValidProfile a ↔ a.IsChain (· ≥ ·) ∧ ∀ e ∈ a, 1 ≤ e := Iff.rfl

instance instDecidablePredIsValidProfile : DecidablePred IsValidProfile := fun _ ↦
  decidable_of_iff _ isValidProfile_iff.symm

theorem isValidProfile_nil : IsValidProfile [] := by simp

@[grind =] theorem isValidProfile_singleton_iff {e : ℕ} :
    IsValidProfile [e] ↔ 1 ≤ e := by simp

theorem isValidProfile_cons_iff {e : ℕ} {tl : List ℕ} :
    IsValidProfile (e :: tl) ↔
      1 ≤ e ∧ IsValidProfile tl ∧ ∀ e' ∈ tl.head?, e' ≤ e := by
  rw [isValidProfile_iff, isValidProfile_iff, List.isChain_cons]
  simp only [List.mem_cons, forall_eq_or_imp]
  exact ⟨fun ⟨⟨hhd, hch⟩, he, htl⟩ ↦ ⟨he, ⟨hch, htl⟩, fun e' he' ↦ hhd e' he'⟩,
    fun ⟨he, ⟨hch, htl⟩, hhd⟩ ↦ ⟨⟨fun e' he' ↦ hhd e' he', hch⟩, he, htl⟩⟩

/-- Integer value $\prod_{i=0}^{k-1} p_i^{a_i}$ associated with an exponent list `a`, where `p_i`
is the $i$-th prime `Nat.nth Nat.Prime i`. -/
noncomputable def profileNat (a : List ℕ) : ℕ :=
  (a.zipIdx.map fun (e, i) ↦ (Nat.nth Nat.Prime i) ^ e).prod

theorem profileNat_def (a : List ℕ) :
    profileNat a = (a.zipIdx.map fun (e, i) ↦ (Nat.nth Nat.Prime i) ^ e).prod := rfl

@[simp, grind =] theorem profileNat_nil : profileNat [] = 1 := rfl

/-- Divisor-count formula $\prod_{e \in a} (e + 1)$ of an exponent list `a`. -/
def profileDiv (a : List ℕ) : ℕ :=
  (a.map (· + 1)).prod

theorem profileDiv_def (a : List ℕ) : profileDiv a = (a.map (· + 1)).prod := rfl

@[simp, grind =] theorem profileDiv_nil : profileDiv [] = 1 := rfl

@[simp, grind =] theorem profileDiv_cons (e : ℕ) (tl : List ℕ) :
    profileDiv (e :: tl) = (e + 1) * profileDiv tl := rfl

theorem profileDiv_pos (a : List ℕ) : 0 < profileDiv a := by
  induction a with
  | nil => simp
  | cons e tl ih => rw [profileDiv_cons]; exact mul_pos (Nat.succ_pos e) ih

private lemma zipIdx_map_prod_aux (a : List ℕ) (k : ℕ) :
    ((a.zipIdx k).map fun (e, i) ↦ (Nat.nth Nat.Prime i) ^ e).prod =
      ∏ j : Fin a.length, (Nat.nth Nat.Prime (k + j.1)) ^ a[j.1] := by
  induction a generalizing k with
  | nil => simp
  | cons e tl ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.prod_cons, List.length_cons]
    rw [Fin.prod_univ_succ, ih (k + 1)]
    simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    omega

/-- Indexed product representation of `profileNat a` over `Fin a.length`. -/
theorem profileNat_eq_prod_fin (a : List ℕ) :
    profileNat a = ∏ j : Fin a.length, (Nat.nth Nat.Prime j.1) ^ a[j.1] := by
  simpa [profileNat_def] using zipIdx_map_prod_aux a 0

/-- Every exponent list `a` evaluates to a positive integer `0 < profileNat a`. -/
theorem profileNat_pos (a : List ℕ) : 0 < profileNat a := by
  rw [profileNat_eq_prod_fin]
  exact Finset.prod_pos fun j _ ↦ pow_pos (Nat.prime_nth_prime j.1).pos _

theorem profileNat_ne_zero (a : List ℕ) : profileNat a ≠ 0 :=
  (profileNat_pos a).ne'

/-- Exact prime factorization of `profileNat a` along `Nat.nth Nat.Prime`. -/
theorem factorization_profileNat_nth (a : List ℕ) (i : ℕ) :
    (profileNat a).factorization (Nat.nth Nat.Prime i) =
      if hi : i < a.length then a[i] else 0 := by
  rw [profileNat_eq_prod_fin]
  have hinj_nth := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin a.length)),
      (Nat.nth Nat.Prime j.1) ^ a[j.1] ≠ 0 :=
    fun j _ ↦ pow_ne_zero _ (Nat.prime_nth_prime j.1).ne_zero
  rw [Nat.factorization_prod_apply hne]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · rw [(Nat.prime_nth_prime i).factorization_pow, Finsupp.single_eq_same]
    · intro j _ hji
      have hne_idx : j.1 ≠ i := fun h ↦ hji (Fin.ext h)
      rw [(Nat.prime_nth_prime j.1).factorization_pow,
        Finsupp.single_eq_of_ne (hinj_nth.ne hne_idx.symm)]
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne_idx : i ≠ j.1 := by omega
    rw [(Nat.prime_nth_prime j.1).factorization_pow, Finsupp.single_eq_of_ne (hinj_nth.ne hne_idx)]

/-- `profileNat` is injective on `{a : List ℕ | IsValidProfile a}`. -/
theorem injOn_profileNat : Set.InjOn profileNat {a : List ℕ | IsValidProfile a} := by
  intro a ha b hb heq
  have hlen : a.length = b.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := factorization_profileNat_nth a a.length
      have h2 := factorization_profileNat_nth b a.length
      rw [heq] at h1
      simp only [lt_self_iff_false, ↓reduceDIte, hlt] at h1 h2
      have hpos : 1 ≤ b[a.length] := hb.2 _ (List.getElem_mem hlt)
      omega
    · have h1 := factorization_profileNat_nth a b.length
      have h2 := factorization_profileNat_nth b b.length
      rw [heq] at h1
      simp only [lt_self_iff_false, ↓reduceDIte, hgt] at h1 h2
      have hpos : 1 ≤ a[b.length] := ha.2 _ (List.getElem_mem hgt)
      omega
  refine List.ext_getElem hlen fun i hi_a hi_b ↦ ?_
  have h1 := factorization_profileNat_nth a i
  have h2 := factorization_profileNat_nth b i
  rw [heq] at h1
  simp only [hi_a, hi_b, ↓reduceDIte] at h1 h2
  omega

private lemma profileDiv_eq_prod_fin (a : List ℕ) :
    profileDiv a = ∏ j : Fin a.length, (a[j.1] + 1) := by
  induction a with
  | nil => simp
  | cons e tl ih =>
    rw [profileDiv_cons, ih]
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]

private lemma primeFactors_profileNat_subset (a : List ℕ) :
    (profileNat a).primeFactors ⊆ (Finset.range a.length).image (Nat.nth Nat.Prime) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp_prime
  have hfp : (profileNat a).factorization p ≠ 0 := by
    rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
  rw [← hp_eq, factorization_profileNat_nth] at hfp
  split_ifs at hfp with hlt
  · exact hp_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
  · exact absurd rfl hfp

/-- The number of positive divisors of `profileNat a` equals `profileDiv a`. -/
theorem card_divisors_profileNat (a : List ℕ) :
    (profileNat a).divisors.card = profileDiv a := by
  have hinj_nth := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  rw [card_divisors_eq_prod_of_subset (profileNat_ne_zero a) (primeFactors_profileNat_subset a),
    Finset.prod_image (fun _ _ _ _ h ↦ hinj_nth h), profileDiv_eq_prod_fin,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ (profileNat a).factorization (Nat.nth Nat.Prime i) + 1)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [factorization_profileNat_nth, dite_eq_left j.2]

/-- Coordinatewise `min` computes the gcd of two profile integers:
`Nat.gcd (profileNat a) (profileNat b) = profileNat (List.zipWith min a b)`. -/
theorem gcd_profileNat (a b : List ℕ) :
    Nat.gcd (profileNat a) (profileNat b) = profileNat (List.zipWith min a b) := by
  refine Nat.eq_of_factorization_eq
    (Nat.gcd_ne_zero_left (profileNat_ne_zero a)) (profileNat_ne_zero _) fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [← Nat.nth_count hp,
      Nat.factorization_gcd (profileNat_ne_zero a) (profileNat_ne_zero b), Finsupp.inf_apply,
      factorization_profileNat_nth, factorization_profileNat_nth, factorization_profileNat_nth]
    set i := Nat.count Nat.Prime p
    have hlen : (List.zipWith min a b).length = min a.length b.length := List.length_zipWith
    by_cases hi : i < (List.zipWith min a b).length
    · have ha : i < a.length := by omega
      have hb : i < b.length := by omega
      simp [ha, hb, List.getElem_zipWith]
    · have hnot : ¬ (i < a.length ∧ i < b.length) := by omega
      by_cases ha : i < a.length
      · have hb : ¬ (i < b.length) := fun h ↦ hnot ⟨ha, h⟩
        simp [ha, hb]
      · simp [ha]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Divisor count of `Nat.gcd (profileNat a) (profileNat b)` via `List.zipWith min`. -/
theorem card_divisors_gcd_profileNat (a b : List ℕ) :
    (Nat.gcd (profileNat a) (profileNat b)).divisors.card = profileDiv (List.zipWith min a b) := by
  rw [gcd_profileNat, card_divisors_profileNat]

private lemma zipIdx_sub_getD_sum_aux (a b : List ℕ) (k : ℕ) :
    ((a.zipIdx k).map fun (ea, i) ↦ ea - (b[i]?).getD 0).sum =
      ∑ j : Fin a.length, (a[j.1] - (b[k + j.1]?).getD 0) := by
  induction a generalizing k with
  | nil => simp
  | cons ea tl ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_succ, ih (k + 1)]
    simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 3
    omega

/-- Deletion distance between two profile integers computed directly on their exponent lists. -/
theorem deletionDist_profileNat (a b : List ℕ) :
    deletionDist (profileNat a) (profileNat b) =
      (a.zipIdx.map fun (ea, i) ↦ ea - (b[i]?).getD 0).sum := by
  have hinj_nth := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  rw [deletionDist_eq_sum_of_subset (primeFactors_profileNat_subset a),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj_nth h),
    ← Fin.sum_univ_eq_sum_range (fun i ↦
      (profileNat a).factorization (Nat.nth Nat.Prime i) -
        (profileNat b).factorization (Nat.nth Nat.Prime i))]
  have hsum := zipIdx_sub_getD_sum_aux a b 0
  simp only [zero_add] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorization_profileNat_nth, dite_eq_left j.2, factorization_profileNat_nth]
  split_ifs with hb <;> simp [hb]

/-- Canonical prime-exponent profile `[v_{p_0}(H), ..., v_{p_{k-1}}(H)]` of a natural number `H`. -/
noncomputable def hcnProfile (H : ℕ) : List ℕ :=
  (List.range H.primeFactors.card).map fun i ↦ H.factorization (Nat.nth Nat.Prime i)

theorem hcnProfile_def (H : ℕ) :
    hcnProfile H =
      (List.range H.primeFactors.card).map fun i ↦ H.factorization (Nat.nth Nat.Prime i) := rfl

/-- For every highly composite number `H`, `hcnProfile H` is a valid non-increasing profile
evaluating to `H` with divisor count `H.divisors.card`. -/
theorem hcnProfile_spec {H : ℕ} (hH : H.IsHighlyComposite) :
    IsValidProfile (hcnProfile H) ∧ profileNat (hcnProfile H) = H ∧
      profileDiv (hcnProfile H) = H.divisors.card := by
  have hnat : profileNat (hcnProfile H) = H := by
    rw [profileNat_eq_prod_fin]
    have hlen : (hcnProfile H).length = H.primeFactors.card := by simp [hcnProfile_def]
    calc
      (∏ j : Fin (hcnProfile H).length, (Nat.nth Nat.Prime j.1) ^ (hcnProfile H)[j.1])
          = ∏ j : Fin H.primeFactors.card,
              (Nat.nth Nat.Prime j.1) ^ H.factorization (Nat.nth Nat.Prime j.1) := by
            refine Finset.prod_equiv (finCongr hlen) (by simp) fun j _ ↦ ?_
            simp only [hcnProfile_def, List.getElem_map, List.getElem_range]
            rfl
      _ = ∏ i ∈ Finset.range H.primeFactors.card,
            (Nat.nth Nat.Prime i) ^ H.factorization (Nat.nth Nat.Prime i) :=
          Fin.prod_univ_eq_prod_range
            (fun i ↦ (Nat.nth Nat.Prime i) ^ H.factorization (Nat.nth Nat.Prime i))
            H.primeFactors.card
      _ = H := prod_nth_prime_pow_of_isHighlyComposite hH
  refine ⟨⟨?_, ?_⟩, hnat, by rw [← card_divisors_profileNat, hnat]⟩
  · rw [hcnProfile_def, List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi ⊢
    exact factorization_nth_anti_of_isHighlyComposite hH (Nat.le_succ i)
  · intro e he
    rw [hcnProfile_def, List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact one_le_factorization_nth_of_isHighlyComposite hH (List.mem_range.mp hi)

/-! ### Completeness of the Profile-Minimum Scan -/

theorem finite_setOf_isValidProfile_le (B : ℕ) :
    {a : List ℕ | IsValidProfile a ∧ profileNat a ≤ B}.Finite := by
  refine Set.Finite.of_finite_image ((Set.finite_Iic B).subset ?_)
    (injOn_profileNat.mono fun _ h ↦ h.1)
  rintro _ ⟨a, ha, rfl⟩
  exact ha.2

/-- Finite set of all valid non-increasing exponent profiles `a` satisfying `profileNat a ≤ B`. -/
noncomputable def boundedProfiles (B : ℕ) : Finset (List ℕ) :=
  (finite_setOf_isValidProfile_le B).toFinset

theorem boundedProfiles_def (B : ℕ) :
    boundedProfiles B = (finite_setOf_isValidProfile_le B).toFinset := rfl

@[simp, grind =] theorem mem_boundedProfiles {B : ℕ} {a : List ℕ} :
    a ∈ boundedProfiles B ↔ IsValidProfile a ∧ profileNat a ≤ B := by
  simp [boundedProfiles_def]

/-- Least integer `profileNat a` among valid profiles `a` up to `B` realizing divisor count `D`
(equal to `0` when no such profile exists). -/
noncomputable def leastProfileForDiv (B D : ℕ) : ℕ :=
  sInf (profileNat '' {a : List ℕ | IsValidProfile a ∧ profileNat a ≤ B ∧ profileDiv a = D})

theorem leastProfileForDiv_def (B D : ℕ) :
    leastProfileForDiv B D =
      sInf (profileNat '' {a : List ℕ | IsValidProfile a ∧ profileNat a ≤ B ∧ profileDiv a = D}) :=
  rfl

theorem leastProfileForDiv_spec {B D : ℕ}
    (hD : ∃ a, IsValidProfile a ∧ profileNat a ≤ B ∧ profileDiv a = D) :
    0 < leastProfileForDiv B D ∧ leastProfileForDiv B D ≤ B ∧
      (leastProfileForDiv B D).divisors.card = D ∧
      (∃ a ∈ boundedProfiles B, profileNat a = leastProfileForDiv B D ∧ profileDiv a = D) ∧
      ∀ a, IsValidProfile a → profileNat a ≤ B → profileDiv a = D →
        leastProfileForDiv B D ≤ profileNat a := by
  obtain ⟨a₀, ha₀_val, ha₀_le, ha₀_div⟩ := hD
  have hne : (profileNat ''
      {a : List ℕ | IsValidProfile a ∧ profileNat a ≤ B ∧ profileDiv a = D}).Nonempty :=
    ⟨profileNat a₀, a₀, ⟨ha₀_val, ha₀_le, ha₀_div⟩, rfl⟩
  obtain ⟨a₁, ⟨ha₁_val, ha₁_le, ha₁_div⟩, ha₁_eq⟩ := Nat.sInf_mem hne
  rw [← leastProfileForDiv_def] at ha₁_eq
  refine ⟨ha₁_eq ▸ profileNat_pos a₁, ha₁_eq ▸ ha₁_le,
    by rw [← ha₁_eq, card_divisors_profileNat, ha₁_div],
    ⟨a₁, mem_boundedProfiles.mpr ⟨ha₁_val, ha₁_le⟩, ha₁_eq, ha₁_div⟩,
    fun a ha_val ha_le ha_div ↦ Nat.sInf_le ⟨a, ⟨ha_val, ha_le, ha_div⟩, rfl⟩⟩

/-- Finite set of least profile representatives across all divisor counts realized up to `B`. -/
noncomputable def retainedProfileMinima (B : ℕ) : Finset ℕ :=
  ((boundedProfiles B).image profileDiv).image (leastProfileForDiv B)

theorem retainedProfileMinima_def (B : ℕ) :
    retainedProfileMinima B =
      ((boundedProfiles B).image profileDiv).image (leastProfileForDiv B) := rfl

private lemma mem_retainedProfileMinima_spec {B n : ℕ} (hn : n ∈ retainedProfileMinima B) :
    0 < n ∧ n ≤ B ∧
      ((boundedProfiles B).filter (fun a ↦ profileNat a = n)).sup profileDiv =
        n.divisors.card := by
  rw [retainedProfileMinima_def, Finset.mem_image] at hn
  obtain ⟨D, hD_mem, rfl⟩ := hn
  rw [Finset.mem_image] at hD_mem
  obtain ⟨a₀, ha₀_mem, hD_eq⟩ := hD_mem
  rw [mem_boundedProfiles] at ha₀_mem
  obtain ⟨hpos, hle, hcard, ⟨a₁, ha₁_mem, ha₁_nat, ha₁_div⟩, _⟩ :=
    leastProfileForDiv_spec ⟨a₀, ha₀_mem.1, ha₀_mem.2, hD_eq⟩
  refine ⟨hpos, hle, le_antisymm ?_ ?_⟩
  · rw [Finset.sup_le_iff]
    intro a ha_filt
    rw [Finset.mem_filter] at ha_filt
    rw [← card_divisors_profileNat, ha_filt.2]
  · calc
      (leastProfileForDiv B D).divisors.card = D := hcard
      _ = profileDiv a₁ := ha₁_div.symm
      _ ≤ ((boundedProfiles B).filter (fun a ↦ profileNat a = leastProfileForDiv B D)).sup
            profileDiv :=
        Finset.le_sup (f := profileDiv) (Finset.mem_filter.mpr ⟨ha₁_mem, ha₁_nat⟩)

private lemma mem_retainedProfileMinima_of_isHighlyComposite {B H : ℕ}
    (hB : H ≤ B) (hH : H.IsHighlyComposite) : H ∈ retainedProfileMinima B := by
  obtain ⟨hval, hnat, hdiv⟩ := hcnProfile_spec hH
  have hnat_le : profileNat (hcnProfile H) ≤ B := by rwa [hnat]
  have hmem_bp : hcnProfile H ∈ boundedProfiles B := mem_boundedProfiles.mpr ⟨hval, hnat_le⟩
  obtain ⟨hpos, _, hcard, _, hmin⟩ :=
    leastProfileForDiv_spec ⟨hcnProfile H, hval, hnat_le, hdiv⟩
  have hle_H : leastProfileForDiv B H.divisors.card ≤ H := by
    have := hmin (hcnProfile H) hval hnat_le hdiv
    rwa [hnat] at this
  have heq : leastProfileForDiv B H.divisors.card = H := by
    rcases eq_or_lt_of_le hle_H with h | hlt
    · exact h
    · exact absurd hcard (hH.card_divisors_lt hpos hlt).ne
  rw [retainedProfileMinima_def, Finset.mem_image]
  exact ⟨H.divisors.card, Finset.mem_image.mpr ⟨hcnProfile H, hmem_bp, hdiv⟩, heq⟩

/-- Given a running divisor-count record `bestD` and a size-ordered list of `(n, D)` pairs, retain
precisely those `n` whose divisor count `D` strictly exceeds all previous divisor counts. -/
def filterStrictIncreasesAux (bestD : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (n, D) :: rest =>
    if bestD < D then n :: filterStrictIncreasesAux D rest
    else filterStrictIncreasesAux bestD rest

@[simp, grind =] theorem filterStrictIncreasesAux_nil (bestD : ℕ) :
    filterStrictIncreasesAux bestD [] = [] := rfl

@[simp, grind =] theorem filterStrictIncreasesAux_cons (bestD n D : ℕ) (rest : List (ℕ × ℕ)) :
    filterStrictIncreasesAux bestD ((n, D) :: rest) =
      if bestD < D then n :: filterStrictIncreasesAux D rest
      else filterStrictIncreasesAux bestD rest := rfl

private lemma filterStrictIncreasesAux_sublist (bestD : ℕ) (xs : List (ℕ × ℕ)) :
    (filterStrictIncreasesAux bestD xs).Sublist (xs.map Prod.fst) := by
  induction xs generalizing bestD with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨n, D⟩
    simp only [filterStrictIncreasesAux_cons, List.map_cons]
    split_ifs
    · exact List.Sublist.cons_cons n (ih D)
    · exact List.Sublist.cons n (ih bestD)

private lemma mem_filterStrictIncreasesAux_iff {xs : List (ℕ × ℕ)}
    (hsorted : (xs.map Prod.fst).Pairwise (· < ·)) (bestD m : ℕ) :
    m ∈ filterStrictIncreasesAux bestD xs ↔
      ∃ D, (m, D) ∈ xs ∧ bestD < D ∧ ∀ p ∈ xs, p.1 < m → p.2 < D := by
  induction xs generalizing bestD with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨n₁, D₁⟩
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hsorted
    obtain ⟨hn₁_lt, hrest_sorted⟩ := hsorted
    simp only [filterStrictIncreasesAux_cons]
    split_ifs with hlt
    · rw [List.mem_cons]
      by_cases hm : m = n₁
      · subst hm
        simp only [true_or, true_iff]
        refine ⟨D₁, List.mem_cons_self, hlt, fun p hp hpm ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hprest
        · exact absurd hpm (lt_irrefl _)
        · exact absurd hpm (hn₁_lt p hprest).not_gt
      · simp only [hm, false_or]
        rw [ih hrest_sorted D₁]
        refine ⟨fun ⟨D, hmem, hD₁, hall⟩ ↦ ⟨D, List.mem_cons_of_mem _ hmem, hlt.trans hD₁,
            fun p hp hpm ↦ ?_⟩,
          fun ⟨D, hmem, _, hall⟩ ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hprest
          · exact hD₁
          · exact hall p hprest hpm
        · rcases List.mem_cons.mp hmem with heq | hmem_rest
          · exact absurd (Prod.mk.inj heq).1 hm
          · exact ⟨D, hmem_rest, hall (n₁, D₁) List.mem_cons_self (hn₁_lt (m, D) hmem_rest),
              fun p hprest hpm ↦ hall p (List.mem_cons_of_mem _ hprest) hpm⟩
    · have hd_le : D₁ ≤ bestD := Nat.le_of_not_lt hlt
      rw [ih hrest_sorted bestD]
      refine ⟨fun ⟨D, hmem_rest, hbest, hall⟩ ↦ ⟨D, List.mem_cons_of_mem _ hmem_rest, hbest,
          fun p hp hpm ↦ ?_⟩,
        fun ⟨D, hmem, hbest, hall⟩ ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hprest
        · exact hd_le.trans_lt hbest
        · exact hall p hprest hpm
      · rcases List.mem_cons.mp hmem with heq | hmem_rest
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact absurd hbest hlt
        · exact ⟨D, hmem_rest, hbest,
            fun p hprest hpm ↦ hall p (List.mem_cons_of_mem _ hprest) hpm⟩

/-- Complete profile-minimum record scan below `B`: enumerate all valid profiles `a` with
`profileNat a ≤ B`, retain for each realized divisor count `D = profileDiv a` only the minimum
`profileNat a`, sort those retained minima by size, and keep strict successive increases of `D`. -/
noncomputable def profileMinimumScan (B : ℕ) : List ℕ :=
  filterStrictIncreasesAux 0
    (((retainedProfileMinima B).sort).map fun n ↦
      (n, ((boundedProfiles B).filter (fun a ↦ profileNat a = n)).sup profileDiv))

theorem profileMinimumScan_def (B : ℕ) :
    profileMinimumScan B =
      filterStrictIncreasesAux 0
        (((retainedProfileMinima B).sort).map fun n ↦
          (n, ((boundedProfiles B).filter (fun a ↦ profileNat a = n)).sup profileDiv)) := rfl

/-- `profileMinimumScan B` is strictly increasing (`Pairwise (· < ·)`). -/
theorem pairwise_lt_profileMinimumScan (B : ℕ) : (profileMinimumScan B).Pairwise (· < ·) := by
  rw [profileMinimumScan_def]
  have hsort : ((retainedProfileMinima B).sort).Pairwise (· < ·) :=
    ((retainedProfileMinima B).sortedLT_sort).pairwise
  have hfst : ((((retainedProfileMinima B).sort).map fun n ↦
      (n, ((boundedProfiles B).filter (fun a ↦ profileNat a = n)).sup profileDiv)).map
        Prod.fst) = (retainedProfileMinima B).sort := by
    simp [List.map_map, Function.comp_def]
  exact (hfst.symm ▸ hsort).sublist (filterStrictIncreasesAux_sublist 0 _)

/-- `profileMinimumScan B` satisfies `List.IsChain (· < ·)`. -/
theorem isChain_lt_profileMinimumScan (B : ℕ) : (profileMinimumScan B).IsChain (· < ·) :=
  List.isChain_iff_pairwise.mpr (pairwise_lt_profileMinimumScan B)

/-- `profileMinimumScan B` is strictly sorted (`List.SortedLT`). -/
theorem sortedLT_profileMinimumScan (B : ℕ) : (profileMinimumScan B).SortedLT :=
  (pairwise_lt_profileMinimumScan B).sortedLT

/-- Membership characterization for the profile-minimum scan: `n ∈ profileMinimumScan B` holds if
and only if `n ≤ B` and `n` is highly composite. -/
@[simp, grind =] theorem mem_profileMinimumScan_iff {B n : ℕ} :
    n ∈ profileMinimumScan B ↔ n ≤ B ∧ n.IsHighlyComposite := by
  set f : ℕ → ℕ := fun m ↦
    ((boundedProfiles B).filter (fun a ↦ profileNat a = m)).sup profileDiv
  set xs : List (ℕ × ℕ) := ((retainedProfileMinima B).sort).map fun m ↦ (m, f m)
  have hsort : ((retainedProfileMinima B).sort).Pairwise (· < ·) :=
    ((retainedProfileMinima B).sortedLT_sort).pairwise
  have hxs_sorted : (xs.map Prod.fst).Pairwise (· < ·) := by
    simpa [xs, List.map_map, Function.comp_def] using hsort
  have hf_eq {m : ℕ} (hm : m ∈ retainedProfileMinima B) :
      0 < m ∧ m ≤ B ∧ f m = m.divisors.card :=
    mem_retainedProfileMinima_spec hm
  change n ∈ filterStrictIncreasesAux 0 xs ↔ n ≤ B ∧ n.IsHighlyComposite
  rw [mem_filterStrictIncreasesAux_iff hxs_sorted 0 n]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hmem_xs, _, hall⟩
    rw [List.mem_map] at hmem_xs
    obtain ⟨m, hm_sort, hm_eq⟩ := hmem_xs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm_eq
    have hm_ret : m ∈ retainedProfileMinima B := (Finset.mem_sort _).mp hm_sort
    obtain ⟨hm_pos, hm_le, hfm⟩ := hf_eq hm_ret
    refine ⟨hm_le, Nat.isHighlyComposite_iff.mpr ⟨hm_pos, fun k hk_pos hk_lt ↦ ?_⟩⟩
    obtain ⟨h, hh_le, hh_hcn, hd_le⟩ := Nat.exists_isHighlyComposite_le_and_card_divisors_ge hk_pos
    have hh_lt_m : h < m := hh_le.trans_lt hk_lt
    have hh_ret : h ∈ retainedProfileMinima B :=
      mem_retainedProfileMinima_of_isHighlyComposite (hh_lt_m.le.trans hm_le) hh_hcn
    have hh_xs : (h, f h) ∈ xs :=
      List.mem_map.mpr ⟨h, (Finset.mem_sort _).mpr hh_ret, rfl⟩
    have hlt_f := hall (h, f h) hh_xs hh_lt_m
    rw [hfm, (hf_eq hh_ret).2.2] at hlt_f
    exact hd_le.trans_lt hlt_f
  · rintro ⟨hn_le, hn_hcn⟩
    have hn_ret : n ∈ retainedProfileMinima B :=
      mem_retainedProfileMinima_of_isHighlyComposite hn_le hn_hcn
    obtain ⟨_, _, hfn⟩ := hf_eq hn_ret
    have hn_div_pos : 0 < n.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn_hcn.ne_zero⟩
    refine ⟨f n, List.mem_map.mpr ⟨n, (Finset.mem_sort _).mpr hn_ret, rfl⟩,
      hfn ▸ hn_div_pos, fun p hp hpm ↦ ?_⟩
    rw [List.mem_map] at hp
    obtain ⟨m, hm_sort, rfl⟩ := hp
    have hm_ret : m ∈ retainedProfileMinima B := (Finset.mem_sort _).mp hm_sort
    obtain ⟨hm_pos, _, hfm⟩ := hf_eq hm_ret
    rw [hfm, hfn]
    exact hn_hcn.card_divisors_lt hm_pos hpm

/-- Completeness of the profile-minimum scan: for every bound `B ≥ 1`, `profileMinimumScan B` is a
strictly increasing list beginning at `1` whose members are precisely the highly composite numbers
at most `B`. -/
theorem profileMinimumScan_complete {B : ℕ} (hB : 1 ≤ B) :
    (profileMinimumScan B).Pairwise (· < ·) ∧
      (profileMinimumScan B).head? = some 1 ∧
      ∀ n : ℕ, n ∈ profileMinimumScan B ↔ n ≤ B ∧ n.IsHighlyComposite := by
  refine ⟨pairwise_lt_profileMinimumScan B, ?_, fun _ ↦ mem_profileMinimumScan_iff⟩
  have h1_mem : 1 ∈ profileMinimumScan B :=
    mem_profileMinimumScan_iff.mpr ⟨hB, Nat.isHighlyComposite_one⟩
  have hp := pairwise_lt_profileMinimumScan B
  cases hls : profileMinimumScan B with
  | nil => simp [hls] at h1_mem
  | cons x rest =>
    rw [hls] at h1_mem hp
    simp only [List.head?_cons, Option.some.injEq]
    rcases List.mem_cons.mp h1_mem with rfl | hrest
    · rfl
    · have hx_lt : x < 1 := (List.pairwise_cons.mp hp).1 1 hrest
      have hx_hcn : x.IsHighlyComposite :=
        (mem_profileMinimumScan_iff.mp (hls ▸ List.mem_cons_self)).2
      exact absurd hx_hcn.pos (by omega)

/-! ### Kernel-Certified Record Census up to `64,250,746,560` -/

/-- First source in a consecutive highly composite pair violating the static half-gcd bound:
`H = 48,886,437,600`. -/
def firstGcdFailH : ℕ := 48886437600

theorem firstGcdFailH_def : firstGcdFailH = 48886437600 := rfl

/-- Target of the first consecutive highly composite pair violating the static half-gcd bound:
`H' = 64,250,746,560`. -/
def firstGcdFailH' : ℕ := 64250746560

theorem firstGcdFailH'_def : firstGcdFailH' = 64250746560 := rfl

theorem firstGcdFailH_eq :
    firstGcdFailH = 2 ^ 5 * 3 ^ 3 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 := by decide

theorem firstGcdFailH'_eq :
    firstGcdFailH' = 2 ^ 6 * 3 ^ 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 := by decide

private def first12Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def first11Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma nth_prime_eq_of_count {p i : ℕ} (h : p.Prime ∧ Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← h.2]
  exact Nat.nth_count h.1

private lemma first12Primes_getElem_eq_nth :
    ∀ i (hi : i < first12Primes.length), first12Primes[i] = Nat.nth Nat.Prime i := by
  intro i hi; have hi12 : i < 12 := hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i'
  · exact (nth_prime_eq_of_count (p := 2) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 3) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 5) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 7) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 11) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 13) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 17) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 19) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 23) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 29) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 31) (by decide)).symm
  · exact (nth_prime_eq_of_count (p := 37) (by decide)).symm
  · omega

private lemma first11Primes_getElem_eq_nth (i : ℕ) (hi : i < first11Primes.length) :
    first11Primes[i] = Nat.nth Nat.Prime i := by
  have hi11 : i < 11 := hi
  have hi12 : i < first12Primes.length := by change i < 12; omega
  have heq : first11Primes[i] = first12Primes[i] := by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i'
    all_goals first | rfl | omega
  exact heq.trans (first12Primes_getElem_eq_nth i hi12)

private def evalProfileVal : List ℕ → List ℕ → ℕ
  | _, [] => 1
  | [], _ :: _ => 1
  | p :: ps, e :: es => p ^ e * evalProfileVal ps es

private lemma evalProfileVal_eq_prod_fin (ps a : List ℕ) (hlen : a.length ≤ ps.length) :
    evalProfileVal ps a = ∏ j : Fin a.length, (ps[j.1]'(by omega)) ^ a[j.1] := by
  induction a generalizing ps with
  | nil => simp [evalProfileVal]
  | cons e es ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps' =>
      simp only [List.length_cons] at hlen; rw [evalProfileVal, ih ps' (by omega)]
      simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ]

private lemma profileNat_eq_evalProfileVal_first11Primes {a : List ℕ} (hlen : a.length ≤ 11) :
    profileNat a = evalProfileVal first11Primes a := by
  rw [profileNat_eq_prod_fin, evalProfileVal_eq_prod_fin first11Primes a hlen]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [first11Primes_getElem_eq_nth j.1 (j.2.trans_le hlen)]

private lemma validProfile_bounds_of_le_firstGcdFailH' {a : List ℕ}
    (ha : IsValidProfile a) (hle : profileNat a ≤ firstGcdFailH') :
    a.length ≤ 11 ∧ ∀ e ∈ a, e ≤ 35 := by
  have hlen : a.length ≤ 11 := by
    by_contra! hgt; have h12 : 12 ≤ a.length := hgt
    set g : ℕ → ℕ := fun i ↦ if hi : i < a.length then (Nat.nth Nat.Prime i) ^ a[i] else 1
    have hprod_le : (∏ j : Fin 12, first12Primes[j.1]'(by exact j.2)) ≤ profileNat a := by
      rw [profileNat_eq_prod_fin]
      calc
        (∏ j : Fin 12, first12Primes[j.1]'(by exact j.2))
            = ∏ j : Fin 12, (Nat.nth Nat.Prime j.1) ^ 1 :=
              Finset.prod_congr rfl fun j _ ↦ by rw [pow_one, first12Primes_getElem_eq_nth j.1 j.2]
        _ ≤ ∏ j : Fin 12, g j.1 := Finset.prod_le_prod fun j _ ↦ by
              have hj_lt : j.1 < a.length := by omega
              simp only [g, hj_lt, ↓reduceDIte]
              exact Nat.pow_le_pow_right (Nat.prime_nth_prime j.1).pos
                (ha.2 _ (List.getElem_mem hj_lt))
        _ = ∏ i ∈ Finset.range 12, g i := Fin.prod_univ_eq_prod_range g 12
        _ ≤ ∏ i ∈ Finset.range a.length, g i :=
              Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h12) fun i _ _ ↦ by
                simp only [g]; split_ifs
                · exact Nat.one_le_pow _ _ (Nat.prime_nth_prime i).pos
                · exact le_rfl
        _ = ∏ j : Fin a.length, g j.1 := (Fin.prod_univ_eq_prod_range g a.length).symm
        _ = ∏ j : Fin a.length, (Nat.nth Nat.Prime j.1) ^ a[j.1] :=
              Finset.prod_congr rfl fun j _ ↦ by simp [g, j.2]
    have hbig : firstGcdFailH' < ∏ j : Fin 12, first12Primes[j.1]'(by exact j.2) := by decide
    omega
  refine ⟨hlen, fun e he ↦ ?_⟩
  cases a with
  | nil => simp at he
  | cons e₀ tl =>
    have he_le_e₀ : e ≤ e₀ := (List.mem_cons.mp he).elim (fun h ↦ h ▸ le_rfl) fun hetl ↦
      (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp ha.1)).1 e hetl
    have h2_pow : 2 ^ e₀ ≤ profileNat (e₀ :: tl) := by
      rw [profileNat_eq_prod_fin]
      simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, List.getElem_cons_zero]
      rw [nth_prime_eq_of_count (p := 2) (by decide)]
      exact Nat.le_mul_of_pos_right _
        (Finset.prod_pos fun j _ ↦ pow_pos (Nat.prime_nth_prime _).pos _)
    have hpow_le : 2 ^ e₀ ≤ 64250746560 := h2_pow.trans hle
    by_contra! he36
    have h36 : 2 ^ 36 ≤ 2 ^ e₀ := Nat.pow_le_pow_right (by omega) (by omega : 36 ≤ e₀)
    omega

private def hcnProfiles83 : List (List ℕ) :=
  [[], [1], [2], [1, 1], [2, 1], [3, 1], [2, 2], [4, 1], [2, 1, 1], [3, 1, 1], [2, 2, 1],
   [4, 1, 1], [3, 2, 1], [4, 2, 1], [3, 1, 1, 1], [2, 2, 1, 1], [4, 1, 1, 1], [3, 2, 1, 1],
   [4, 2, 1, 1], [3, 3, 1, 1], [5, 2, 1, 1], [4, 3, 1, 1], [6, 2, 1, 1], [4, 2, 2, 1],
   [3, 2, 1, 1, 1], [4, 4, 1, 1], [5, 2, 2, 1], [4, 2, 1, 1, 1], [3, 3, 1, 1, 1],
   [5, 2, 1, 1, 1], [4, 3, 1, 1, 1], [6, 2, 1, 1, 1], [4, 2, 2, 1, 1], [5, 3, 1, 1, 1],
   [4, 4, 1, 1, 1], [5, 2, 2, 1, 1], [6, 3, 1, 1, 1], [4, 2, 1, 1, 1, 1], [3, 3, 1, 1, 1, 1],
   [5, 2, 1, 1, 1, 1], [4, 3, 1, 1, 1, 1], [6, 2, 1, 1, 1, 1], [4, 2, 2, 1, 1, 1],
   [5, 3, 1, 1, 1, 1], [4, 4, 1, 1, 1, 1], [5, 2, 2, 1, 1, 1], [6, 3, 1, 1, 1, 1],
   [4, 3, 2, 1, 1, 1], [6, 2, 2, 1, 1, 1], [7, 3, 1, 1, 1, 1], [5, 3, 2, 1, 1, 1],
   [4, 4, 2, 1, 1, 1], [4, 3, 1, 1, 1, 1, 1], [6, 3, 2, 1, 1, 1], [4, 2, 2, 1, 1, 1, 1],
   [5, 3, 1, 1, 1, 1, 1], [4, 4, 1, 1, 1, 1, 1], [5, 2, 2, 1, 1, 1, 1], [6, 3, 1, 1, 1, 1, 1],
   [4, 3, 2, 1, 1, 1, 1], [6, 2, 2, 1, 1, 1, 1], [7, 3, 1, 1, 1, 1, 1], [5, 3, 2, 1, 1, 1, 1],
   [4, 4, 2, 1, 1, 1, 1], [4, 3, 1, 1, 1, 1, 1, 1], [6, 3, 2, 1, 1, 1, 1],
   [5, 4, 2, 1, 1, 1, 1], [5, 3, 1, 1, 1, 1, 1, 1], [4, 4, 1, 1, 1, 1, 1, 1],
   [6, 4, 2, 1, 1, 1, 1], [5, 2, 2, 1, 1, 1, 1, 1], [6, 3, 1, 1, 1, 1, 1, 1],
   [4, 3, 2, 1, 1, 1, 1, 1], [6, 2, 2, 1, 1, 1, 1, 1], [7, 3, 1, 1, 1, 1, 1, 1],
   [5, 3, 2, 1, 1, 1, 1, 1], [4, 4, 2, 1, 1, 1, 1, 1], [6, 3, 2, 1, 1, 1, 1, 1],
   [5, 4, 2, 1, 1, 1, 1, 1], [7, 3, 2, 1, 1, 1, 1, 1], [6, 4, 2, 1, 1, 1, 1, 1],
   [5, 3, 2, 2, 1, 1, 1, 1], [6, 3, 1, 1, 1, 1, 1, 1, 1]]

private def hcnPairs83 : List (ℕ × ℕ) :=
  hcnProfiles83.map fun a ↦ (evalProfileVal first11Primes a, profileDiv a)

private def hcnList83 : List ℕ := hcnPairs83.map Prod.fst

private def isDominatedBy : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | (H, dH) :: rest, val, div =>
    if val < H then false else decide (div ≤ dH) || isDominatedBy rest val div

private lemma exists_of_isDominatedBy {hcns : List (ℕ × ℕ)} {val div : ℕ}
    (h : isDominatedBy hcns val div = true) : ∃ q ∈ hcns, q.1 ≤ val ∧ div ≤ q.2 := by
  induction hcns with
  | nil => simp [isDominatedBy] at h
  | cons hd rest ih =>
    rcases hd with ⟨H, dH⟩; simp only [isDominatedBy] at h
    split_ifs at h with hlt
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.elim (fun hd_le ↦ ⟨(H, dH), List.mem_cons_self, Nat.le_of_not_lt hlt, hd_le⟩)
        fun hrest ↦ let ⟨q, hq_mem, hq1, hq2⟩ := ih hrest
          ⟨q, List.mem_cons_of_mem _ hq_mem, hq1, hq2⟩

private def forExpUpTo (p B curVal div e₀ : ℕ) (cont : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if curVal ≤ B then
      cont e₀ curVal (div * (e₀ + 1)) && forExpUpTo p B (curVal * p) div (e₀ + 1) cont fuel
    else true

private lemma forExpUpTo_spec {p B curVal div e₀ fuel : ℕ} {cont : ℕ → ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (htrue : forExpUpTo p B curVal div e₀ cont fuel = true)
    {k : ℕ} (hk : k < fuel) (hle : curVal * p ^ k ≤ B) :
    cont (e₀ + k) (curVal * p ^ k) (div * (e₀ + k + 1)) = true := by
  induction fuel generalizing curVal e₀ k with
  | zero => omega
  | succ fuel ih =>
    have hcur_le : curVal ≤ B := (Nat.le_mul_of_pos_right curVal (Nat.pow_pos hp)).trans hle
    simp only [forExpUpTo, hcur_le, ↓reduceIte, Bool.and_eq_true] at htrue
    cases k with
    | zero => simpa using htrue.1
    | succ k' =>
      have hpow : curVal * p ^ (k' + 1) = (curVal * p) * p ^ k' := by rw [pow_succ']; ring
      rw [hpow, show e₀ + (k' + 1) = (e₀ + 1) + k' by omega]
      exact ih htrue.2 (Nat.lt_of_succ_lt_succ hk) (hpow ▸ hle)

private def checkProfilesFrom (hcns : List (ℕ × ℕ)) (B : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, val, div => isDominatedBy hcns val div
  | p :: ps, maxE, val, div =>
    isDominatedBy hcns val div &&
      forExpUpTo p B (val * p) div 1 (fun e v d ↦ checkProfilesFrom hcns B ps e v d) maxE

private lemma checkProfilesFrom_spec {hcns : List (ℕ × ℕ)} {B : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, 1 ≤ p) :
    ∀ {maxE val div : ℕ} {a : List ℕ},
      checkProfilesFrom hcns B ps maxE val div = true → a.length ≤ ps.length →
      IsValidProfile a → (∀ e ∈ a, e ≤ maxE) → val * evalProfileVal ps a ≤ B →
      isDominatedBy hcns (val * evalProfileVal ps a) (div * profileDiv a) = true := by
  induction ps with
  | nil =>
    intro maxE val div a hchk hlen _ _ _
    cases a with
    | nil => simpa [checkProfilesFrom, evalProfileVal] using hchk
    | cons _ _ => simp at hlen
  | cons p ps' ih =>
    intro maxE val div a hchk hlen hval_a hmax hle_B
    have hp1 : 1 ≤ p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps', 1 ≤ q := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    simp only [checkProfilesFrom, Bool.and_eq_true] at hchk
    cases a with
    | nil => simpa [evalProfileVal] using hchk.1
    | cons e tl =>
      obtain ⟨he1, hval_tl, hhd⟩ := isValidProfile_cons_iff.mp hval_a
      have he_max : e ≤ maxE := hmax e List.mem_cons_self
      have htl_max : ∀ e' ∈ tl, e' ≤ e := by
        cases tl with
        | nil => simp
        | cons e₁ tl' =>
          intro e' he'; have h1 : e₁ ≤ e := hhd e₁ rfl
          exact (List.mem_cons.mp he').elim (fun h ↦ h ▸ h1) fun he'_tl' ↦
            ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hval_tl.1)).1 e' he'_tl').trans h1
      have hpos_rest : 0 < evalProfileVal ps' tl := by
        rw [evalProfileVal_eq_prod_fin ps' tl (by simpa using hlen)]
        exact Finset.prod_pos fun j _ ↦ Nat.pow_pos (hps' _ (List.getElem_mem _))
      have heval_eq : val * evalProfileVal (p :: ps') (e :: tl) =
          (val * p ^ e) * evalProfileVal ps' tl := by simp only [evalProfileVal]; ring
      have hpow_e : (val * p) * p ^ (e - 1) = val * p ^ e := by
        conv_rhs => rw [← Nat.sub_add_cancel he1, pow_succ]
        ring
      have hpe_le : (val * p) * p ^ (e - 1) ≤ B :=
        hpow_e.trans_le ((Nat.le_mul_of_pos_right _ hpos_rest).trans (heval_eq ▸ hle_B))
      have hstep := forExpUpTo_spec hp1 hchk.2 (k := e - 1) (by omega) hpe_le
      rw [hpow_e, show 1 + (e - 1) = e by omega] at hstep
      have hres := ih hps' hstep (by simpa using hlen) hval_tl htl_max (heval_eq ▸ hle_B)
      simpa [heval_eq, profileDiv_cons, mul_assoc] using hres

private lemma hcnProfiles83_props :
    (∀ a ∈ hcnProfiles83, a.length ≤ 11) ∧
      (hcnPairs83.map Prod.fst).IsChain (· < ·) ∧
      (hcnPairs83.map Prod.snd).IsChain (· < ·) ∧
      (∀ q ∈ hcnPairs83, q.1 ≤ firstGcdFailH') ∧
      checkProfilesFrom hcnPairs83 firstGcdFailH' first11Primes 35 1 1 = true := by decide

private lemma hcnPairs83_card_divisors {H dH : ℕ} (hmem : (H, dH) ∈ hcnPairs83) :
    0 < H ∧ H ≤ firstGcdFailH' ∧ H.divisors.card = dH := by
  have hle : H ≤ firstGcdFailH' := hcnProfiles83_props.2.2.2.1 (H, dH) hmem
  rw [hcnPairs83, List.mem_map] at hmem; obtain ⟨a, ha_mem, heq⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hlen : a.length ≤ 11 := hcnProfiles83_props.1 a ha_mem
  rw [← profileNat_eq_evalProfileVal_first11Primes hlen] at hle ⊢
  exact ⟨profileNat_pos a, hle, card_divisors_profileNat a⟩

private lemma hcnPairs83_dominates {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ firstGcdFailH') :
    ∃ q ∈ hcnPairs83, q.1 ≤ m ∧ m.divisors.card ≤ q.2 := by
  obtain ⟨h, hh_le, hh_hcn, hd_le⟩ := Nat.exists_isHighlyComposite_le_and_card_divisors_ge hm_pos
  obtain ⟨hval, hnat, hdiv⟩ := hcnProfile_spec hh_hcn
  have hh_le_B : profileNat (hcnProfile h) ≤ firstGcdFailH' := by rw [hnat]; exact hh_le.trans hm_le
  obtain ⟨hlen, hmax⟩ := validProfile_bounds_of_le_firstGcdFailH' hval hh_le_B
  have heval : evalProfileVal first11Primes (hcnProfile h) = h :=
    (profileNat_eq_evalProfileVal_first11Primes hlen).symm.trans hnat
  have hdom := checkProfilesFrom_spec (by decide) hcnProfiles83_props.2.2.2.2 hlen hval hmax
    (by simp [heval, hh_le.trans hm_le])
  simp only [one_mul, heval, hdiv] at hdom
  obtain ⟨q, hq_mem, hq1, hq2⟩ := exists_of_isDominatedBy hdom
  exact ⟨q, hq_mem, hq1.trans hh_le, hd_le.trans hq2⟩

private lemma hcnList83_pairwise_lt : hcnList83.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp hcnProfiles83_props.2.1

private lemma isHighlyComposite_iff_mem_hcnList83 {n : ℕ} (hn_le : n ≤ firstGcdFailH') :
    n.IsHighlyComposite ↔ n ∈ hcnList83 := by
  have hfst_pw : (hcnPairs83.map Prod.fst).Pairwise (· < ·) := hcnList83_pairwise_lt
  have hsnd_pw : (hcnPairs83.map Prod.snd).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hcnProfiles83_props.2.2.1
  refine ⟨fun hn_hcn ↦ ?_, fun hn_mem ↦ ?_⟩
  · obtain ⟨⟨H, dH⟩, hmem, hH_le, hd_le⟩ := hcnPairs83_dominates hn_hcn.pos hn_le
    obtain ⟨hH_pos, _, hH_card⟩ := hcnPairs83_card_divisors hmem
    exact (eq_or_lt_of_le hH_le).elim (fun h ↦ h ▸ List.mem_map_of_mem hmem) fun hlt ↦
      absurd (hd_le.trans_eq hH_card.symm) (hn_hcn.card_divisors_lt hH_pos hlt).not_ge
  · rw [hcnList83, List.mem_map] at hn_mem; obtain ⟨⟨H, dH⟩, hmem, rfl⟩ := hn_mem
    obtain ⟨hH_pos, _, hH_card⟩ := hcnPairs83_card_divisors hmem
    refine Nat.isHighlyComposite_iff.mpr ⟨hH_pos, fun m hm_pos hm_lt ↦ ?_⟩
    obtain ⟨⟨H₁, dH₁⟩, hmem₁, hH₁_le, hd₁_le⟩ :=
      hcnPairs83_dominates hm_pos (hm_lt.le.trans hn_le)
    have hH₁_lt : H₁ < H := hH₁_le.trans_lt hm_lt
    obtain ⟨i, hi, heq_i⟩ := List.getElem_of_mem hmem₁
    obtain ⟨j, hj, heq_j⟩ := List.getElem_of_mem hmem
    have hij : i < j := by
      by_contra! hji
      rcases eq_or_lt_of_le hji with rfl | hlt_ji
      · rw [heq_i] at heq_j; exact hH₁_lt.ne (Prod.mk.inj heq_j).1
      · have hgt : (hcnPairs83.map Prod.fst)[j]'(by simpa using hj) <
            (hcnPairs83.map Prod.fst)[i]'(by simpa using hi) :=
          List.pairwise_iff_getElem.mp hfst_pw j i (by simpa using hj) (by simpa using hi) hlt_ji
        simp only [List.getElem_map, heq_j, heq_i] at hgt; omega
    have hd_lt : (hcnPairs83.map Prod.snd)[i]'(by simpa using hi) <
        (hcnPairs83.map Prod.snd)[j]'(by simpa using hj) :=
      List.pairwise_iff_getElem.mp hsnd_pw i j (by simpa using hi) (by simpa using hj) hij
    simp only [List.getElem_map, heq_i, heq_j] at hd_lt
    exact (hd₁_le.trans_lt hd_lt).trans_eq hH_card.symm

private lemma eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a tl₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b tl₂ =>
      obtain ⟨ha_lt, htl₁_pw⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb_lt, htl₂_pw⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_tl₂; · rfl
        rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_tl₁; · rfl
        exact absurd (hb_lt a ha_tl₂) (ha_lt b hb_tl₁).not_gt
      subst hab; congr 1
      refine ih htl₁_pw htl₂_pw fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
          fun heq ↦ absurd (heq ▸ ha_lt x hx) (lt_irrefl _)
      · exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
          fun heq ↦ absurd (heq ▸ hb_lt x hx) (lt_irrefl _)

private lemma profileMinimumScan_eq_filter_hcnList83 {B : ℕ} (hB : B ≤ firstGcdFailH') :
    profileMinimumScan B = hcnList83.filter (· ≤ B) := by
  refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_profileMinimumScan B)
    (hcnList83_pairwise_lt.filter _) fun n ↦ ?_
  rw [mem_profileMinimumScan_iff, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hle, hhcn⟩ ↦ ⟨(isHighlyComposite_iff_mem_hcnList83 (hle.trans hB)).mp hhcn, hle⟩,
    fun ⟨hmem, hle⟩ ↦ ⟨hle, (isHighlyComposite_iff_mem_hcnList83 (hle.trans hB)).mpr hmem⟩⟩

private lemma hcnList83_le_firstGcdFailH' : ∀ x ∈ hcnList83, x ≤ firstGcdFailH' := by decide

private lemma isConsecutiveHCN_hcnList83_succ {i : ℕ} (hi : i + 1 < hcnList83.length) :
    IsConsecutiveHCN (hcnList83[i]'(by omega)) (hcnList83[i + 1]'hi) := by
  have hi0 : i < hcnList83.length := by omega
  have hle_i := hcnList83_le_firstGcdFailH' _ (List.getElem_mem hi0)
  have hle_i1 := hcnList83_le_firstGcdFailH' _ (List.getElem_mem hi)
  have hhcn_i := (isHighlyComposite_iff_mem_hcnList83 hle_i).mpr (List.getElem_mem hi0)
  have hhcn_i1 := (isHighlyComposite_iff_mem_hcnList83 hle_i1).mpr (List.getElem_mem hi)
  have hlt :=
    List.pairwise_iff_getElem.mp hcnList83_pairwise_lt i (i + 1) hi0 hi (Nat.lt_succ_self i)
  refine isConsecutiveHCN_iff.mpr ⟨hhcn_i, hhcn_i1, hlt, fun m hm1 hm2 hm_hcn ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem
    ((isHighlyComposite_iff_mem_hcnList83 (hm2.le.trans hle_i1)).mp hm_hcn)
  have hir : i < r := by
    by_contra! hri
    exact (eq_or_lt_of_le hri).elim (fun h ↦ hm1.ne (by simp [h])) fun hlt_ri ↦
      (List.pairwise_iff_getElem.mp hcnList83_pairwise_lt r i hr hi0 hlt_ri).not_gt hm1
  have hri1 : r < i + 1 := by
    by_contra! hi1r
    exact (eq_or_lt_of_le hi1r).elim (fun h ↦ hm2.ne (by simp [h])) fun hlt_i1r ↦
      (List.pairwise_iff_getElem.mp hcnList83_pairwise_lt (i + 1) r hi hr hlt_i1r).not_gt hm2
  omega

private lemma exists_idx_of_isConsecutiveHCN {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hH' : H' ≤ firstGcdFailH') :
    ∃ (i : ℕ) (hi : i + 1 < hcnList83.length),
      H = hcnList83[i]'(by omega) ∧ H' = hcnList83[i + 1]'hi := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem
    ((isHighlyComposite_iff_mem_hcnList83 (h.lt.le.trans hH')).mp h.left)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((isHighlyComposite_iff_mem_hcnList83 hH').mp h.right)
  have hij : i < j := by
    by_contra! hji
    exact (eq_or_lt_of_le hji).elim (fun heq ↦ h.lt.ne (by simp [heq])) fun hlt_ji ↦
      (List.pairwise_iff_getElem.mp hcnList83_pairwise_lt j i hj hi hlt_ji).not_gt h.lt
  have hji1 : j = i + 1 := by
    by_contra hne; have hi1_lt_j : i + 1 < j := by omega
    have hi1_len : i + 1 < hcnList83.length := hi1_lt_j.trans hj
    have hm_gt :=
      List.pairwise_iff_getElem.mp hcnList83_pairwise_lt i (i + 1) hi hi1_len (Nat.lt_succ_self i)
    have hm_lt := List.pairwise_iff_getElem.mp hcnList83_pairwise_lt (i + 1) j hi1_len hj hi1_lt_j
    exact h.not_isHighlyComposite_of_oo hm_gt hm_lt
      ((isHighlyComposite_iff_mem_hcnList83 (hm_lt.le.trans hH')).mpr (List.getElem_mem hi1_len))
  subst hji1; exact ⟨i, hj, rfl, rfl⟩

private lemma hcnList83_getElem_eq_profileNat (i : ℕ) (hi : i < hcnProfiles83.length) :
    (hcnList83[i]'(by simpa [hcnList83, hcnPairs83] using hi)) = profileNat hcnProfiles83[i] := by
  have hlen : hcnProfiles83[i].length ≤ 11 := hcnProfiles83_props.1 _ (List.getElem_mem hi)
  simp [hcnList83, hcnPairs83, profileNat_eq_evalProfileVal_first11Primes hlen]

/-! ### First Failure of the Static Half-gcd Bound and the $B = 10^6$ Census -/

theorem firstGcdFailH_eq_profileNat :
    firstGcdFailH = profileNat [5, 3, 2, 2, 1, 1, 1, 1] := by
  rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide

theorem firstGcdFailH'_eq_profileNat :
    firstGcdFailH' = profileNat [6, 3, 1, 1, 1, 1, 1, 1, 1] := by
  rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide

/-- `firstGcdFailH` has `3,456` positive divisors. -/
theorem card_divisors_firstGcdFailH : firstGcdFailH.divisors.card = 3456 := by
  rw [firstGcdFailH_eq_profileNat, card_divisors_profileNat]; decide

/-- `firstGcdFailH'` has `3,584` positive divisors. -/
theorem card_divisors_firstGcdFailH' : firstGcdFailH'.divisors.card = 3584 := by
  rw [firstGcdFailH'_eq_profileNat, card_divisors_profileNat]; decide

/-- `Nat.gcd firstGcdFailH firstGcdFailH'` has `1,536` positive divisors. -/
theorem card_divisors_gcd_firstGcdFail :
    (Nat.gcd firstGcdFailH firstGcdFailH').divisors.card = 1536 := by
  rw [firstGcdFailH_eq_profileNat, firstGcdFailH'_eq_profileNat, card_divisors_gcd_profileNat]
  decide

/-- Exact static overlap ratio `d(gcd(H, H')) / d(H) = 4 / 9` at `(firstGcdFailH, firstGcdFailH')`.
-/
theorem gcd_ratio_firstGcdFail :
    ((Nat.gcd firstGcdFailH firstGcdFailH').divisors.card : ℚ) /
      (firstGcdFailH.divisors.card : ℚ) = 4 / 9 := by
  rw [card_divisors_gcd_firstGcdFail, card_divisors_firstGcdFailH]; norm_num

/-- The static overlap ratio `4 / 9` at `(firstGcdFailH, firstGcdFailH')` falls strictly below
`1 / 2`. -/
theorem gcd_ratio_firstGcdFail_lt_half :
    ((Nat.gcd firstGcdFailH firstGcdFailH').divisors.card : ℚ) /
      (firstGcdFailH.divisors.card : ℚ) < 1 / 2 := by
  rw [gcd_ratio_firstGcdFail]; norm_num

/-- `firstGcdFailH = 48,886,437,600` and `firstGcdFailH' = 64,250,746,560` form a consecutive pair
of highly composite numbers. -/
theorem isConsecutiveHCN_firstGcdFail : IsConsecutiveHCN firstGcdFailH firstGcdFailH' := by
  have hconsec := isConsecutiveHCN_hcnList83_succ (i := 81) (by decide)
  have heq1 : hcnList83[81]'(by decide) = firstGcdFailH := by decide
  have heq2 : hcnList83[81 + 1]'(by decide) = firstGcdFailH' := by decide
  simpa [heq1, heq2] using hconsec

private lemma check_first81_half_gcd_bool :
    ((List.range 81).all fun i ↦
      decide (profileDiv ((hcnProfiles83[i]?).getD []) ≤
        2 * profileDiv (List.zipWith min
          ((hcnProfiles83[i]?).getD []) ((hcnProfiles83[i + 1]?).getD [])))) = true := by decide

/-- Minimality of the first static overlap counterexample: for every consecutive highly composite
pair `H < H'` with `H < firstGcdFailH`, the half-gcd inequality
`1 / 2 ≤ d(gcd(H, H')) / d(H)` holds. -/
theorem first_half_gcd_counterexample {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hH : H < firstGcdFailH) :
    (1 / 2 : ℚ) ≤ ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) := by
  have hH'_le_H0 : H' ≤ firstGcdFailH := by
    by_contra! hlt; exact h.not_isHighlyComposite_of_oo hH hlt isConsecutiveHCN_firstGcdFail.left
  have hH'_le : H' ≤ firstGcdFailH' := hH'_le_H0.trans isConsecutiveHCN_firstGcdFail.lt.le
  obtain ⟨i, hi, rfl, rfl⟩ := exists_idx_of_isConsecutiveHCN h hH'_le
  have h81_eq : hcnList83[81]'(by decide) = firstGcdFailH := by decide
  have hi_lt_81 : i < 81 := by
    by_contra! h81_le
    rcases eq_or_lt_of_le h81_le with rfl | hgt
    · exact hH.ne h81_eq
    · have hgt_val := List.pairwise_iff_getElem.mp hcnList83_pairwise_lt 81 i (by decide)
        (by omega) hgt
      rw [h81_eq] at hgt_val; omega
  have hi_prof : i < hcnProfiles83.length := by change i < 83; omega
  have hi1_prof : i + 1 < hcnProfiles83.length := by change i + 1 < 83; omega
  rw [hcnList83_getElem_eq_profileNat i hi_prof, hcnList83_getElem_eq_profileNat (i + 1) hi1_prof,
    card_divisors_gcd_profileNat, card_divisors_profileNat]
  have hnat : profileDiv hcnProfiles83[i] ≤
      2 * profileDiv (List.zipWith min hcnProfiles83[i] hcnProfiles83[i + 1]) := by
    simpa [hi_prof, hi1_prof] using
      (List.all_eq_true.mp check_first81_half_gcd_bool) i (List.mem_range.mpr hi_lt_81)
  have hpos : (0 : ℚ) < (profileDiv hcnProfiles83[i] : ℚ) := Nat.cast_pos.mpr (profileDiv_pos _)
  rw [div_le_div_iff₀ (by norm_num) hpos, one_mul, mul_comm _ 2]
  exact_mod_cast hnat

/-- Complete count of highly composite numbers up to `firstGcdFailH' = 64,250,746,560`: there are
exactly `83` records. -/
theorem length_profileMinimumScan_firstGcdFailH' :
    (profileMinimumScan firstGcdFailH').length = 83 := by
  rw [profileMinimumScan_eq_filter_hcnList83 le_rfl]; decide

/-- Complete count of highly composite numbers up to `10 ^ 6`: there are `38` records (and hence
`37` consecutive transitions). -/
theorem length_profileMinimumScan_million : (profileMinimumScan (10 ^ 6)).length = 38 := by
  rw [profileMinimumScan_eq_filter_hcnList83 (by decide)]; decide

/-- Zero static half-gcd violations below `10 ^ 6`: every consecutive highly composite pair
`H < H'` with `H' ≤ 10 ^ 6` satisfies `1 / 2 ≤ d(gcd(H, H')) / d(H)`. -/
theorem half_le_gcd_ratio_up_to_million {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hH' : H' ≤ 10 ^ 6) :
    (1 / 2 : ℚ) ≤ ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) :=
  first_half_gcd_counterexample h (h.lt.trans_le (hH'.trans (by decide)))

/-- The minimum static overlap ratio `1 / 2` among consecutive highly composite pairs up to
`10 ^ 6` is attained (specifically at `(27720, 45360)`). -/
theorem exists_gcd_ratio_eq_half_up_to_million :
    ∃ H H' : ℕ, IsConsecutiveHCN H H' ∧ H' ≤ 10 ^ 6 ∧
      ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) = 1 / 2 := by
  have hconsec : IsConsecutiveHCN 27720 45360 := by
    have hc := isConsecutiveHCN_hcnList83_succ (i := 24) (by decide)
    have heq1 : hcnList83[24]'(by decide) = 27720 := by decide
    have heq2 : hcnList83[24 + 1]'(by decide) = 45360 := by decide
    simpa [heq1, heq2] using hc
  have hp1 : 27720 = profileNat [3, 2, 1, 1, 1] := by
    rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide
  have hp2 : 45360 = profileNat [4, 4, 1, 1] := by
    rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide
  refine ⟨27720, 45360, hconsec, by decide, ?_⟩
  rw [hp1, hp2, card_divisors_gcd_profileNat, card_divisors_profileNat]; norm_num [profileDiv]

/-! ### Anatomy of the First Static Counterexample -/

/-- Exact gcd `g = gcd(H, H') = 1,396,755,360` of the first static counterexample. -/
theorem gcd_firstGcdFail : Nat.gcd firstGcdFailH firstGcdFailH' = 1396755360 := by decide

theorem gcd_firstGcdFail_eq :
    Nat.gcd firstGcdFailH firstGcdFailH' = 2 ^ 5 * 3 ^ 3 * 5 * 7 * 11 * 13 * 17 * 19 := by decide

/-- Exact target-only factor `C = H' / gcd(H, H') = 46` of the first static counterexample. -/
theorem div_gcd_firstGcdFailH' :
    firstGcdFailH' / Nat.gcd firstGcdFailH firstGcdFailH' = 46 := by decide

/-- Exact source-only factor `H / gcd(H, H') = 35` of the first static counterexample. -/
theorem div_gcd_firstGcdFailH :
    firstGcdFailH / Nat.gcd firstGcdFailH firstGcdFailH' = 35 := by decide

/-- Deletion distance `L_-(H, H') = 2` of the first static counterexample. -/
theorem deletionDist_firstGcdFail : deletionDist firstGcdFailH firstGcdFailH' = 2 := by
  rw [firstGcdFailH_eq_profileNat, firstGcdFailH'_eq_profileNat, deletionDist_profileNat]; decide

/-- Insertion distance `L_+(H, H') = 2` of the first static counterexample. -/
theorem insertionDist_firstGcdFail : insertionDist firstGcdFailH firstGcdFailH' = 2 := by
  rw [insertionDist_eq_deletionDist_swap, firstGcdFailH_eq_profileNat,
    firstGcdFailH'_eq_profileNat, deletionDist_profileNat]
  decide

/-- Total $\ell^1$ prime-exponent distance `L(H, H') = 4` of the first static counterexample. -/
theorem geodesicLength_firstGcdFail : geodesicLength firstGcdFailH firstGcdFailH' = 4 := by
  rw [geodesicLength_def, deletionDist_firstGcdFail, insertionDist_firstGcdFail]

/-- Optimal `H'`-admissible prime-exponent geodesic
`[48886437600, 6983776800, 13967553600, 2793510720, 64250746560]` for `(firstGcdFailH,
firstGcdFailH')`, interleaving `* 2` between `/ 7` and `/ 5` before `* 23`. -/
def firstGcdFailOptimalPath : List ℕ :=
  [48886437600, 6983776800, 13967553600, 2793510720, 64250746560]

theorem firstGcdFailOptimalPath_def :
    firstGcdFailOptimalPath =
      [48886437600, 6983776800, 13967553600, 2793510720, 64250746560] := rfl

/-- `firstGcdFailOptimalPath` is an `H'`-admissible directed exponent-lattice geodesic from
`firstGcdFailH` to `firstGcdFailH'`. -/
theorem isAdmissibleGeodesic_firstGcdFailOptimalPath :
    IsAdmissibleGeodesic firstGcdFailH' firstGcdFailH firstGcdFailH' firstGcdFailOptimalPath := by
  rw [isAdmissibleGeodesic_iff, isExponentGeodesic_iff, geodesicLength_firstGcdFail]
  refine ⟨⟨by decide, by decide, rfl, rfl, ?_, rfl⟩, by decide⟩
  rw [firstGcdFailOptimalPath_def]
  refine List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr ⟨?_,
    List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩⟩
  · exact isPrimeStep_iff.mpr ⟨by decide, by decide, 7, by decide, Or.inr (by decide)⟩
  · exact isPrimeStep_iff.mpr ⟨by decide, by decide, 2, by decide, Or.inl (by decide)⟩
  · exact isPrimeStep_iff.mpr ⟨by decide, by decide, 5, by decide, Or.inr (by decide)⟩
  · exact isPrimeStep_iff.mpr ⟨by decide, by decide, 23, by decide, Or.inl (by decide)⟩

private lemma card_divisors_6983776800 : (6983776800 : ℕ).divisors.card = 2304 := by
  have heq : (6983776800 : ℕ) = profileNat [5, 3, 2, 1, 1, 1, 1, 1] := by
    rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide
  rw [heq, card_divisors_profileNat]; decide

private lemma card_divisors_13967553600 : (13967553600 : ℕ).divisors.card = 2688 := by
  have heq : (13967553600 : ℕ) = profileNat [6, 3, 2, 1, 1, 1, 1, 1] := by
    rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide
  rw [heq, card_divisors_profileNat]; decide

private lemma card_divisors_2793510720 : (2793510720 : ℕ).divisors.card = 1792 := by
  have heq : (2793510720 : ℕ) = profileNat [6, 3, 1, 1, 1, 1, 1, 1] := by
    rw [profileNat_eq_evalProfileVal_first11Primes (by decide)]; decide
  rw [heq, card_divisors_profileNat]; decide

private lemma card_divisors_1396755360 : (1396755360 : ℕ).divisors.card = 1536 := by
  rw [← gcd_firstGcdFail, card_divisors_gcd_firstGcdFail]

/-- Exact vertex divisor counts `[3456, 2304, 2688, 1792, 3584]` along `firstGcdFailOptimalPath`. -/
theorem map_card_divisors_firstGcdFailOptimalPath :
    firstGcdFailOptimalPath.map (fun z ↦ z.divisors.card) = [3456, 2304, 2688, 1792, 3584] := by
  rw [firstGcdFailOptimalPath_def]
  simp only [List.map_cons, List.map_nil, ← firstGcdFailH_def, ← firstGcdFailH'_def,
    card_divisors_firstGcdFailH, card_divisors_6983776800, card_divisors_13967553600,
    card_divisors_2793510720, card_divisors_firstGcdFailH']

/-- Bottleneck divisor capacity `geodesicCap firstGcdFailOptimalPath = 1792`. -/
theorem geodesicCap_firstGcdFailOptimalPath : geodesicCap firstGcdFailOptimalPath = 1792 := by
  rw [firstGcdFailOptimalPath_def, geodesicCap_cons_cons, geodesicCap_cons_cons,
    geodesicCap_cons_cons, geodesicCap_cons_cons, geodesicCap_singleton,
    ← firstGcdFailH_def, ← firstGcdFailH'_def, card_divisors_firstGcdFailH,
    card_divisors_6983776800, card_divisors_13967553600, card_divisors_2793510720,
    card_divisors_firstGcdFailH']
  decide

/-- Optimal `H'`-admissible geodesic bottleneck capacity
`optimalGeodesicCap firstGcdFailH' firstGcdFailH firstGcdFailH' = 1792`. -/
theorem optimalGeodesicCap_firstGcdFail :
    optimalGeodesicCap firstGcdFailH' firstGcdFailH firstGcdFailH' = 1792 := by
  apply le_antisymm
  · rw [optimalGeodesicCap_le_iff]; intro γ hγ
    obtain ⟨hgeo, hadm⟩ := isAdmissibleGeodesic_iff.mp hγ
    have hlen : γ.length = 5 := by rw [hgeo.length_eq, geodesicLength_firstGcdFail]
    rcases γ with _ | ⟨z₀, _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | ⟨z₄, _ | _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    swap
    · simp at hlen
    have hz₄ : z₄ = firstGcdFailH' := Option.some.inj (by simpa using hgeo.getLast?_eq); subst hz₄
    set g : ℕ := 1396755360
    have hg_pos : 0 < g := by decide
    have hH'_g : firstGcdFailH' = g * 46 := by decide
    have hg_eq : Nat.gcd firstGcdFailH firstGcdFailH' = g := gcd_firstGcdFail
    have hz₂_mem : z₂ ∈ [z₀, z₁, z₂, z₃, firstGcdFailH'] := by simp
    have hz₃_mem : z₃ ∈ [z₀, z₁, z₂, z₃, firstGcdFailH'] := by simp
    obtain ⟨q₂, rfl⟩ : g ∣ z₂ := hg_eq ▸ (hgeo.gcd_dvd_and_dvd_lcm_of_mem hz₂_mem).1
    obtain ⟨q₃, rfl⟩ : g ∣ z₃ := hg_eq ▸ (hgeo.gcd_dvd_and_dvd_lcm_of_mem hz₃_mem).1
    have hq₂_le : q₂ ≤ 46 := by have := hadm (g * q₂) hz₂_mem; omega
    have hq₃_le : q₃ ≤ 46 := by have := hadm (g * q₃) hz₃_mem; omega
    have hch := hgeo.isChain_primeStep
    have hstep23 : IsPrimeStep (g * q₂) (g * q₃) :=
      (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1
    have hstep34 : IsPrimeStep (g * q₃) firstGcdFailH' :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).2).1
    rw [isPrimeStep_iff] at hstep23 hstep34
    obtain ⟨_, _, p, hp, hp_eq | hp_eq⟩ := hstep34
    · rw [hH'_g, mul_assoc] at hp_eq
      have h46 : 46 = q₃ * p := Nat.mul_left_cancel hg_pos hp_eq
      have hp_cases : p = 2 ∨ p = 23 := by
        have hdvd : p ∣ 2 * 23 := ⟨q₃, by rw [mul_comm p q₃]; exact h46⟩
        exact (hp.dvd_mul.mp hdvd).elim
          (fun h2 ↦ Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2))
          fun h23 ↦ Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h23)
      rcases hp_cases with rfl | rfl
      · have hq₃_23 : q₃ = 23 := by omega
        subst hq₃_23
        obtain ⟨_, _, p', hp', hp'_eq | hp'_eq⟩ := hstep23
        · rw [mul_assoc] at hp'_eq
          have h23 : 23 = q₂ * p' := Nat.mul_left_cancel hg_pos hp'_eq
          have hdvd23 : p' ∣ 23 := ⟨q₂, by rw [mul_comm]; exact h23⟩
          have hp'_23 : p' = 23 := (Nat.prime_dvd_prime_iff_eq hp' (by decide)).mp hdvd23
          subst hp'_23; have hq₂_1 : q₂ = 1 := by omega
          subst hq₂_1
          exact (geodesicCap_le_of_mem hz₂_mem).trans
            (by rw [mul_one, card_divisors_1396755360]; decide)
        · rw [mul_assoc] at hp'_eq
          have hq₂_mul : q₂ = 23 * p' := Nat.mul_left_cancel hg_pos hp'_eq
          have hp'_ge : 2 ≤ p' := hp'.two_le
          have hq₂_46 : q₂ = 46 := by omega
          subst hq₂_46; have hnodup := hgeo.nodup; rw [← hH'_g] at hnodup; simp at hnodup
      · have hq₃_2 : q₃ = 2 := by omega
        subst hq₃_2
        exact (geodesicCap_le_of_mem hz₃_mem).trans
          (by rw [show g * 2 = 2793510720 by decide, card_divisors_2793510720])
    · rw [hH'_g, mul_assoc] at hp_eq
      have hq₃_mul : q₃ = 46 * p := Nat.mul_left_cancel hg_pos hp_eq
      have hp_ge : 2 ≤ p := hp.two_le
      omega
  · rw [← geodesicCap_firstGcdFailOptimalPath]
    exact geodesicCap_le_optimalGeodesicCap isAdmissibleGeodesic_firstGcdFailOptimalPath

/-- Exact normalized geodesic capacity
`betaGeo firstGcdFailH firstGcdFailH' = 14 / 27` of the first static counterexample. -/
theorem betaGeo_firstGcdFail : betaGeo firstGcdFailH firstGcdFailH' = 14 / 27 := by
  rw [betaGeo_def, optimalGeodesicCap_firstGcdFail, card_divisors_firstGcdFailH]; norm_num

/-- Despite `d(gcd(H, H')) / d(H) = 4 / 9 < 1 / 2`, the normalized dynamic geodesic capacity at
`(firstGcdFailH, firstGcdFailH')` strictly exceeds `1 / 2`. -/
theorem half_lt_betaGeo_firstGcdFail :
    (1 / 2 : ℚ) < betaGeo firstGcdFailH firstGcdFailH' := by
  rw [betaGeo_firstGcdFail]; norm_num

end Papers.arxiv_2608_17045
