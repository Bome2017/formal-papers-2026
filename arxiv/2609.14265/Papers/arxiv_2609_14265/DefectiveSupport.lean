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

public import Papers.arxiv_2609_14265.Dynamics

/-!
# Nonsaturated Supports, Full Return, and Target Episodes

Queue saturation, eventual full return, tail cutoffs, free/full/proper/nonfree term
classifications, target episode grammar, the episode count bound, and top-rank impossibility for
the greedy rank-capped Enots--Wolley sequence `EnotsWolley.enotsWolleyCapped`.

## Main declarations

- Saturation:
  `EnotsWolley.IsSaturated`, `EnotsWolley.isSaturated_def`, `EnotsWolley.isSaturated_iff`,
  `EnotsWolley.isSaturated_iff_infinite_primeFactors_eq`.
- Eventual full return and cutoffs:
  `EnotsWolley.eventually_full_return`,
  `EnotsWolley.IsFullReturnCutoff`, `EnotsWolley.isFullReturnCutoff_def`,
  `EnotsWolley.isFullReturnCutoff_iff`, `EnotsWolley.IsFullReturnCutoff.mono`,
  `EnotsWolley.IsTailCutoff`, `EnotsWolley.isTailCutoff_def`, `EnotsWolley.isTailCutoff_iff`,
  `EnotsWolley.exists_isTailCutoff_of_not_isSaturated`.
- Term classifications relative to a support `T`:
  `EnotsWolley.IsFreeTerm`, `EnotsWolley.isFreeTerm_def`, `EnotsWolley.isFreeTerm_iff`,
  `EnotsWolley.IsFullTerm`, `EnotsWolley.isFullTerm_def`, `EnotsWolley.isFullTerm_iff`,
  `EnotsWolley.IsProperTerm`, `EnotsWolley.isProperTerm_def`, `EnotsWolley.isProperTerm_iff`,
  `EnotsWolley.IsNonfreeTerm`, `EnotsWolley.isNonfreeTerm_def`, `EnotsWolley.isNonfreeTerm_iff`,
  `EnotsWolley.isNonfreeTerm_iff_not_isFreeTerm`,
  `EnotsWolley.isNonfreeTerm_iff_isFullTerm_or_isProperTerm`,
  `EnotsWolley.isProperTerm_iff_isNonfreeTerm_and_not_isFullTerm`,
  `EnotsWolley.isFreeTerm_or_isFullTerm_or_isProperTerm`,
  `EnotsWolley.IsProperTerm.isNonfreeTerm`, `EnotsWolley.IsFullTerm.isNonfreeTerm`,
  `EnotsWolley.IsProperTerm.not_isFreeTerm`, `EnotsWolley.IsFreeTerm.not_isProperTerm`,
  `EnotsWolley.IsFullTerm.not_isProperTerm`, `EnotsWolley.IsProperTerm.not_isFullTerm`,
  `EnotsWolley.IsFullTerm.not_isFreeTerm`, `EnotsWolley.IsFreeTerm.not_isFullTerm`.
- Target episodes and episode grammar:
  `EnotsWolley.IsTargetEpisode`, `EnotsWolley.isTargetEpisode_def`,
  `EnotsWolley.isTargetEpisode_iff`, `EnotsWolley.isFullTerm_of_isTargetEpisode_start`,
  `EnotsWolley.episode_length_le_two_and_free_gap`, `EnotsWolley.isProperTerm_episode`,
  `EnotsWolley.infinite_fullTerms_tail`.
- Episode count bound and top-rank impossibility:
  `EnotsWolley.properTailCount`, `EnotsWolley.properTailCount_def`,
  `EnotsWolley.fullTailCount`, `EnotsWolley.fullTailCount_def`,
  `EnotsWolley.properTailCount_le_fullTailCount`,
  `EnotsWolley.card_lt_of_isAllowedSupport_of_not_isSaturated`,
  `EnotsWolley.isSaturated_of_card_eq`.

## Source correspondence

- `02-defective-support.tex` (`\label{sec:defective}`,
  `lines 1–137`): queue saturation `\mathrm{Sat}(S)`, eventual full return, full-return and tail
  cutoffs (`\eqref{eq:tail-cutoff}`),
  free/full/proper/nonfree term classifications, target episodes and episode grammar, episode
  count bound (`\eqref{eq:episode-bound}`), and
  top-rank impossibility (`\eqref{eq:defective-rank-range}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace EnotsWolley

/-! ### Saturation -/

/-- Queue saturation predicate `\mathrm{Sat}(S)`: every member of `exactSupportQueue S` occurs
in `enotsWolleyCapped K`. -/
def IsSaturated (K : ℕ) (S : Finset ℕ) : Prop :=
  exactSupportQueue S ⊆ Set.range (enotsWolleyCapped K)

/-- Definitional expansion of `IsSaturated`. -/
theorem isSaturated_def (K : ℕ) (S : Finset ℕ) :
    IsSaturated K S = (exactSupportQueue S ⊆ Set.range (enotsWolleyCapped K)) :=
  rfl

/-- Characterization of `IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff {K : ℕ} {S : Finset ℕ} :
    IsSaturated K S ↔ exactSupportQueue S ⊆ Set.range (enotsWolleyCapped K) :=
  Iff.rfl

/-- For `K ≥ 2` and an allowed support `S`, queue saturation is equivalent to `S` occurring
infinitely often as the exact prime-factor support along `enotsWolleyCapped K`. -/
theorem isSaturated_iff_infinite_primeFactors_eq {K : ℕ} (hK : 2 ≤ K) {S : Finset ℕ}
    (hS : IsAllowedSupport K S) :
    IsSaturated K S ↔ {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}.Infinite := by
  constructor
  · intro hsat
    have hS' := isAllowedSupport_iff.mp hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hQ_inf : (exactSupportQueue S).Infinite := infinite_exactSupportQueue hSne hS'.1
    by_contra hnot
    have hfin : {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}.Finite :=
      Set.not_infinite.mp hnot
    have hsub :
        exactSupportQueue S ⊆
          enotsWolleyCapped K '' {n : ℕ | (enotsWolleyCapped K n).primeFactors = S} := by
      intro m hm
      obtain ⟨n, hn⟩ := (isSaturated_iff.mp hsat) hm
      refine ⟨n, ?_, hn⟩
      change (enotsWolleyCapped K n).primeFactors = S
      rw [hn]
      exact (mem_exactSupportQueue.mp hm).2
    exact hQ_inf ((hfin.image (enotsWolleyCapped K)).subset hsub)
  · intro hinf
    exact isSaturated_iff.mpr (exactSupportQueue_subset_range_of_infinite hK hS hinf)

/-! ### Eventual full return and cutoffs -/

/-- Eventual full return: for `K ≥ 2` and an allowed nonsaturated support `S`, after some finite
index every transition at `n ≥ 2` from an `S`-free term to a term meeting `S` contains all of
`S`. -/
theorem eventually_full_return {K : ℕ} (hK : 2 ≤ K) {S : Finset ℕ}
    (hS : IsAllowedSupport K S) (hnot : ¬ IsSaturated K S) :
    ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n →
      Disjoint (enotsWolleyCapped K (n - 1)).primeFactors S →
      ((enotsWolleyCapped K n).primeFactors ∩ S).Nonempty →
      S ⊆ (enotsWolleyCapped K n).primeFactors := by
  have hfin : {n : ℕ | (enotsWolleyCapped K n).primeFactors = S}.Finite := by
    by_contra hinf
    exact hnot ((isSaturated_iff_infinite_primeFactors_eq hK hS).mpr (Set.not_finite.mp hinf))
  obtain ⟨N, hN⟩ := eventually_not_isLocallyAdmissibleAt_of_finite hK hS hfin
  refine ⟨N, fun n hn hn2 hdisj hinter ↦ ?_⟩
  by_contra hnot_sub
  have hnov : (S \ (enotsWolleyCapped K n).primeFactors).Nonempty :=
    Finset.sdiff_nonempty.mpr hnot_sub
  have hadm : IsLocallyAdmissibleAt K (n + 1) S := by
    refine isLocallyAdmissibleAt_iff.mpr (isLocallyAdmissibleSupport_iff.mpr ⟨hS, ?_, ?_, ?_⟩)
    · simpa [show n + 1 - 1 = n by omega, Finset.inter_comm] using hinter
    · simpa [show n + 1 - 2 = n - 1 by omega] using hdisj.symm
    · simpa [show n + 1 - 1 = n by omega] using hnov
  exact hN (n + 1) (by omega) hadm

/-- Full-return cutoff `N` for support `S`: after `N`, exact support `S` never occurs, `S` is
never locally admissible, and every transition ending after `N` at index `n ≥ 2` from an `S`-free
term to a term meeting `S` contains all of `S`. -/
def IsFullReturnCutoff (K : ℕ) (S : Finset ℕ) (N : ℕ) : Prop :=
  (∀ n > N, (enotsWolleyCapped K n).primeFactors ≠ S) ∧
  (∀ n > N, ¬ IsLocallyAdmissibleAt K n S) ∧
  (∀ n > N, 2 ≤ n →
    Disjoint (enotsWolleyCapped K (n - 1)).primeFactors S →
    ((enotsWolleyCapped K n).primeFactors ∩ S).Nonempty →
    S ⊆ (enotsWolleyCapped K n).primeFactors)

/-- Definitional expansion of `IsFullReturnCutoff`. -/
theorem isFullReturnCutoff_def (K : ℕ) (S : Finset ℕ) (N : ℕ) :
    IsFullReturnCutoff K S N =
      ((∀ n > N, (enotsWolleyCapped K n).primeFactors ≠ S) ∧
      (∀ n > N, ¬ IsLocallyAdmissibleAt K n S) ∧
      (∀ n > N, 2 ≤ n →
        Disjoint (enotsWolleyCapped K (n - 1)).primeFactors S →
        ((enotsWolleyCapped K n).primeFactors ∩ S).Nonempty →
        S ⊆ (enotsWolleyCapped K n).primeFactors)) :=
  rfl

/-- Characterization of `IsFullReturnCutoff`. -/
@[simp, grind =]
theorem isFullReturnCutoff_iff {K : ℕ} {S : Finset ℕ} {N : ℕ} :
    IsFullReturnCutoff K S N ↔
      (∀ n > N, (enotsWolleyCapped K n).primeFactors ≠ S) ∧
      (∀ n > N, ¬ IsLocallyAdmissibleAt K n S) ∧
      (∀ n > N, 2 ≤ n →
        Disjoint (enotsWolleyCapped K (n - 1)).primeFactors S →
        ((enotsWolleyCapped K n).primeFactors ∩ S).Nonempty →
        S ⊆ (enotsWolleyCapped K n).primeFactors) :=
  Iff.rfl

/-- Any index `M ≥ N` remains a full-return cutoff whenever `N` is a full-return cutoff. -/
theorem IsFullReturnCutoff.mono {K : ℕ} {S : Finset ℕ} {N M : ℕ}
    (hN : IsFullReturnCutoff K S N) (hNM : N ≤ M) :
    IsFullReturnCutoff K S M := by
  rcases isFullReturnCutoff_iff.mp hN with ⟨h1, h2, h3⟩
  exact isFullReturnCutoff_iff.mpr
    ⟨fun n hn ↦ h1 n (by omega), fun n hn ↦ h2 n (by omega), fun n hn ↦ h3 n (by omega)⟩

/-- Tail cutoff `n₀` for support `T`: `n₀ ≥ 2` is a full-return cutoff whose term
`enotsWolleyCapped K n₀` has prime support disjoint from `T`. -/
def IsTailCutoff (K : ℕ) (T : Finset ℕ) (n₀ : ℕ) : Prop :=
  2 ≤ n₀ ∧ IsFullReturnCutoff K T n₀ ∧ Disjoint (enotsWolleyCapped K n₀).primeFactors T

/-- Definitional expansion of `IsTailCutoff`. -/
theorem isTailCutoff_def (K : ℕ) (T : Finset ℕ) (n₀ : ℕ) :
    IsTailCutoff K T n₀ =
      (2 ≤ n₀ ∧ IsFullReturnCutoff K T n₀ ∧
        Disjoint (enotsWolleyCapped K n₀).primeFactors T) :=
  rfl

/-- Characterization of `IsTailCutoff`. -/
@[simp, grind =]
theorem isTailCutoff_iff {K : ℕ} {T : Finset ℕ} {n₀ : ℕ} :
    IsTailCutoff K T n₀ ↔
      2 ≤ n₀ ∧ IsFullReturnCutoff K T n₀ ∧
        Disjoint (enotsWolleyCapped K n₀).primeFactors T :=
  Iff.rfl

/-- Every allowed nonsaturated support `T` for `K ≥ 2` admits a tail cutoff `n₀`. -/
theorem exists_isTailCutoff_of_not_isSaturated {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) (hnot : ¬ IsSaturated K T) :
    ∃ n₀ : ℕ, IsTailCutoff K T n₀ := by
  have hfin : {n : ℕ | (enotsWolleyCapped K n).primeFactors = T}.Finite := by
    by_contra hinf
    exact hnot ((isSaturated_iff_infinite_primeFactors_eq hK hT).mpr (Set.not_finite.mp hinf))
  obtain ⟨M₁, hM₁⟩ := hfin.bddAbove
  obtain ⟨M₂, hM₂⟩ := eventually_not_isLocallyAdmissibleAt_of_finite hK hT hfin
  obtain ⟨M₃, hM₃⟩ := eventually_full_return hK hT hnot
  let N : ℕ := max 2 (max M₁ (max M₂ M₃))
  have hN_full : IsFullReturnCutoff K T N := by
    refine isFullReturnCutoff_iff.mpr ⟨?_, ?_, ?_⟩
    · intro n hn heq
      have hle : n ≤ M₁ := hM₁ heq
      omega
    · intro n hn
      exact hM₂ n (by omega)
    · intro n hn
      exact hM₃ n (by omega)
  have hdisj_inf : {n : ℕ | Disjoint (enotsWolleyCapped K n).primeFactors T}.Infinite :=
    infinite_disjoint_primeFactors_enotsWolleyCapped hK (isAllowedSupport_iff.mp hT).1
  obtain ⟨n₀, hn₀_disj, hn₀_gt⟩ := hdisj_inf.exists_gt N
  exact ⟨n₀, by omega, hN_full.mono (by omega), hn₀_disj⟩

/-! ### Free, full, proper, and nonfree terms -/

/-- A term `enotsWolleyCapped K n` is `T`-free if its prime support is disjoint from `T`. -/
def IsFreeTerm (K : ℕ) (T : Finset ℕ) (n : ℕ) : Prop :=
  Disjoint (enotsWolleyCapped K n).primeFactors T

/-- Definitional expansion of `IsFreeTerm`. -/
theorem isFreeTerm_def (K : ℕ) (T : Finset ℕ) (n : ℕ) :
    IsFreeTerm K T n = Disjoint (enotsWolleyCapped K n).primeFactors T :=
  rfl

/-- Characterization of `IsFreeTerm`. -/
@[simp, grind =]
theorem isFreeTerm_iff {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsFreeTerm K T n ↔ Disjoint (enotsWolleyCapped K n).primeFactors T :=
  Iff.rfl

/-- A term `enotsWolleyCapped K n` is `T`-full if its prime support contains all of `T`. -/
def IsFullTerm (K : ℕ) (T : Finset ℕ) (n : ℕ) : Prop :=
  T ⊆ (enotsWolleyCapped K n).primeFactors

/-- Definitional expansion of `IsFullTerm`. -/
theorem isFullTerm_def (K : ℕ) (T : Finset ℕ) (n : ℕ) :
    IsFullTerm K T n = (T ⊆ (enotsWolleyCapped K n).primeFactors) :=
  rfl

/-- Characterization of `IsFullTerm`. -/
@[simp, grind =]
theorem isFullTerm_iff {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsFullTerm K T n ↔ T ⊆ (enotsWolleyCapped K n).primeFactors :=
  Iff.rfl

/-- A term `enotsWolleyCapped K n` is `T`-proper if its prime support meets `T` without
containing all of `T`. -/
def IsProperTerm (K : ℕ) (T : Finset ℕ) (n : ℕ) : Prop :=
  ((enotsWolleyCapped K n).primeFactors ∩ T).Nonempty ∧
    ¬ T ⊆ (enotsWolleyCapped K n).primeFactors

/-- Definitional expansion of `IsProperTerm`. -/
theorem isProperTerm_def (K : ℕ) (T : Finset ℕ) (n : ℕ) :
    IsProperTerm K T n =
      (((enotsWolleyCapped K n).primeFactors ∩ T).Nonempty ∧
        ¬ T ⊆ (enotsWolleyCapped K n).primeFactors) :=
  rfl

/-- Characterization of `IsProperTerm`. -/
@[simp, grind =]
theorem isProperTerm_iff {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsProperTerm K T n ↔
      ((enotsWolleyCapped K n).primeFactors ∩ T).Nonempty ∧
        ¬ T ⊆ (enotsWolleyCapped K n).primeFactors :=
  Iff.rfl

/-- A term `enotsWolleyCapped K n` is `T`-nonfree if its prime support meets `T`. -/
def IsNonfreeTerm (K : ℕ) (T : Finset ℕ) (n : ℕ) : Prop :=
  ((enotsWolleyCapped K n).primeFactors ∩ T).Nonempty

/-- Definitional expansion of `IsNonfreeTerm`. -/
theorem isNonfreeTerm_def (K : ℕ) (T : Finset ℕ) (n : ℕ) :
    IsNonfreeTerm K T n = ((enotsWolleyCapped K n).primeFactors ∩ T).Nonempty :=
  rfl

/-- Characterization of `IsNonfreeTerm`. -/
@[simp, grind =]
theorem isNonfreeTerm_iff {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsNonfreeTerm K T n ↔ ((enotsWolleyCapped K n).primeFactors ∩ T).Nonempty :=
  Iff.rfl

/-- A term is `T`-nonfree if and only if it is not `T`-free. -/
theorem isNonfreeTerm_iff_not_isFreeTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsNonfreeTerm K T n ↔ ¬ IsFreeTerm K T n :=
  Finset.not_disjoint_iff_nonempty_inter.symm

/-- A term is `T`-proper if and only if it is `T`-nonfree and not `T`-full. -/
theorem isProperTerm_iff_isNonfreeTerm_and_not_isFullTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsProperTerm K T n ↔ IsNonfreeTerm K T n ∧ ¬ IsFullTerm K T n :=
  Iff.rfl

/-- A `T`-proper term is `T`-nonfree. -/
theorem IsProperTerm.isNonfreeTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsProperTerm K T n) :
    IsNonfreeTerm K T n :=
  (isProperTerm_iff.mp h).1

/-- When `T` is nonempty, a `T`-full term is `T`-nonfree. -/
theorem IsFullTerm.isNonfreeTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsFullTerm K T n)
    (hT : T.Nonempty) : IsNonfreeTerm K T n := by
  rw [isNonfreeTerm_iff, Finset.inter_eq_right.mpr (isFullTerm_iff.mp h)]
  exact hT

/-- When `T` is nonempty, a term is `T`-nonfree if and only if it is either `T`-full or
`T`-proper. -/
theorem isNonfreeTerm_iff_isFullTerm_or_isProperTerm {K : ℕ} {T : Finset ℕ} (hT : T.Nonempty)
    {n : ℕ} :
    IsNonfreeTerm K T n ↔ IsFullTerm K T n ∨ IsProperTerm K T n := by
  constructor
  · intro hnfree
    by_cases hfull : IsFullTerm K T n
    · exact Or.inl hfull
    · exact Or.inr (isProperTerm_iff.mpr ⟨isNonfreeTerm_iff.mp hnfree, isFullTerm_iff.not.mp hfull⟩)
  · rintro (hfull | hprop)
    · exact hfull.isNonfreeTerm hT
    · exact hprop.isNonfreeTerm

/-- Every index `n` satisfies at least one of `IsFreeTerm`, `IsFullTerm`, or `IsProperTerm`. -/
theorem isFreeTerm_or_isFullTerm_or_isProperTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} :
    IsFreeTerm K T n ∨ IsFullTerm K T n ∨ IsProperTerm K T n := by
  by_cases hfree : IsFreeTerm K T n
  · exact Or.inl hfree
  · by_cases hfull : IsFullTerm K T n
    · exact Or.inr (Or.inl hfull)
    · exact Or.inr (Or.inr (isProperTerm_iff.mpr
        ⟨isNonfreeTerm_iff.mp (isNonfreeTerm_iff_not_isFreeTerm.mpr hfree),
          isFullTerm_iff.not.mp hfull⟩))

/-- A `T`-proper term is not `T`-free. -/
theorem IsProperTerm.not_isFreeTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsProperTerm K T n) :
    ¬ IsFreeTerm K T n :=
  isNonfreeTerm_iff_not_isFreeTerm.mp h.isNonfreeTerm

/-- A `T`-free term is not `T`-proper. -/
theorem IsFreeTerm.not_isProperTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsFreeTerm K T n) :
    ¬ IsProperTerm K T n :=
  fun hp ↦ hp.not_isFreeTerm h

/-- A `T`-full term is not `T`-proper. -/
theorem IsFullTerm.not_isProperTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsFullTerm K T n) :
    ¬ IsProperTerm K T n :=
  fun hp ↦ (isProperTerm_iff.mp hp).2 (isFullTerm_iff.mp h)

/-- A `T`-proper term is not `T`-full. -/
theorem IsProperTerm.not_isFullTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsProperTerm K T n) :
    ¬ IsFullTerm K T n :=
  fun hf ↦ hf.not_isProperTerm h

/-- When `T` is nonempty, a `T`-full term is not `T`-free. -/
theorem IsFullTerm.not_isFreeTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsFullTerm K T n)
    (hT : T.Nonempty) : ¬ IsFreeTerm K T n :=
  isNonfreeTerm_iff_not_isFreeTerm.mp (h.isNonfreeTerm hT)

/-- When `T` is nonempty, a `T`-free term is not `T`-full. -/
theorem IsFreeTerm.not_isFullTerm {K : ℕ} {T : Finset ℕ} {n : ℕ} (h : IsFreeTerm K T n)
    (hT : T.Nonempty) : ¬ IsFullTerm K T n :=
  fun hf ↦ hf.not_isFreeTerm hT h

/-! ### Target episodes and episode grammar -/

/-- A maximal block `[a, b]` of consecutive `T`-nonfree terms in the tail `n > n₀`, bounded on
both sides by `T`-free terms `a - 1` and `b + 1`. -/
def IsTargetEpisode (K : ℕ) (T : Finset ℕ) (n₀ a b : ℕ) : Prop :=
  n₀ < a ∧ a ≤ b ∧ IsFreeTerm K T (a - 1) ∧
    (∀ k, a ≤ k → k ≤ b → IsNonfreeTerm K T k) ∧ IsFreeTerm K T (b + 1)

/-- Definitional expansion of `IsTargetEpisode`. -/
theorem isTargetEpisode_def (K : ℕ) (T : Finset ℕ) (n₀ a b : ℕ) :
    IsTargetEpisode K T n₀ a b =
      (n₀ < a ∧ a ≤ b ∧ IsFreeTerm K T (a - 1) ∧
        (∀ k, a ≤ k → k ≤ b → IsNonfreeTerm K T k) ∧ IsFreeTerm K T (b + 1)) :=
  rfl

/-- Characterization of `IsTargetEpisode`. -/
@[simp, grind =]
theorem isTargetEpisode_iff {K : ℕ} {T : Finset ℕ} {n₀ a b : ℕ} :
    IsTargetEpisode K T n₀ a b ↔
      n₀ < a ∧ a ≤ b ∧ IsFreeTerm K T (a - 1) ∧
        (∀ k, a ≤ k → k ≤ b → IsNonfreeTerm K T k) ∧ IsFreeTerm K T (b + 1) :=
  Iff.rfl

private lemma isFullTerm_of_tail_transition {K : ℕ} {T : Finset ℕ} {n₀ n : ℕ}
    (hcut : IsTailCutoff K T n₀) (hn : n₀ < n) (hprev : IsFreeTerm K T (n - 1))
    (hcur : IsNonfreeTerm K T n) :
    IsFullTerm K T n := by
  rcases isTailCutoff_iff.mp hcut with ⟨hn₀2, hfullcut, _⟩
  exact isFullTerm_iff.mpr
    ((isFullReturnCutoff_iff.mp hfullcut).2.2 n hn (by omega)
      (isFreeTerm_iff.mp hprev) (isNonfreeTerm_iff.mp hcur))

/-- Under a tail cutoff `n₀`, the starter index `a` of any target episode is a `T`-full term. -/
theorem isFullTerm_of_isTargetEpisode_start {K : ℕ} {T : Finset ℕ} {n₀ a b : ℕ}
    (hcut : IsTailCutoff K T n₀) (hep : IsTargetEpisode K T n₀ a b) :
    IsFullTerm K T a := by
  rcases isTargetEpisode_iff.mp hep with ⟨ha_gt, hab, ha_prev, hnonfree, _⟩
  exact isFullTerm_of_tail_transition hcut ha_gt ha_prev (hnonfree a le_rfl hab)

/-- Episode grammar: for `K ≥ 2` and a tail cutoff `n₀`, every target episode `[a, b]` has
length at most two (`b ≤ a + 1`) and is followed by at least two consecutive `T`-free terms
(`b + 1` and `b + 2`). -/
theorem episode_length_le_two_and_free_gap {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    {n₀ a b : ℕ} (hcut : IsTailCutoff K T n₀) (hep : IsTargetEpisode K T n₀ a b) :
    b ≤ a + 1 ∧ IsFreeTerm K T (b + 1) ∧ IsFreeTerm K T (b + 2) := by
  rcases isTargetEpisode_iff.mp hep with ⟨ha_gt, hab, _, hnonfree, hb1_free⟩
  have ha_full : IsFullTerm K T a := isFullTerm_of_isTargetEpisode_start hcut hep
  have ha2_free : IsFreeTerm K T (a + 2) := by
    refine isFreeTerm_iff.mpr ?_
    exact (disjoint_primeFactors_enotsWolleyCapped_add_two hK a).mono_right
      (isFullTerm_iff.mp ha_full)
  have hba1 : b ≤ a + 1 := by
    by_contra! hgt
    have hnon : IsNonfreeTerm K T (a + 2) := hnonfree (a + 2) (by omega) hgt
    exact (isNonfreeTerm_iff_not_isFreeTerm.mp hnon) ha2_free
  have hb2_free : IsFreeTerm K T (b + 2) := by
    rcases show b = a ∨ b = a + 1 by omega with rfl | rfl
    · exact ha2_free
    · by_contra hnot
      have hb2_non : IsNonfreeTerm K T (a + 1 + 2) :=
        isNonfreeTerm_iff_not_isFreeTerm.mpr hnot
      have hb2_full : IsFullTerm K T (a + 1 + 2) :=
        isFullTerm_of_tail_transition hcut (by omega)
          (by simpa [show a + 1 + 2 - 1 = a + 1 + 1 by omega] using hb1_free) hb2_non
      obtain ⟨t, ht⟩ := isNonfreeTerm_iff.mp (hnonfree (a + 1) (by omega) (by omega))
      rw [Finset.mem_inter] at ht
      have ht_full : t ∈ (enotsWolleyCapped K (a + 1 + 2)).primeFactors :=
        isFullTerm_iff.mp hb2_full ht.2
      exact Finset.disjoint_left.mp
        (disjoint_primeFactors_enotsWolleyCapped_add_two hK (a + 1)) ht_full ht.1
  exact ⟨hba1, hb1_free, hb2_free⟩

/-- For `K ≥ 2` and a tail cutoff `n₀`, every `T`-proper term `n > n₀` in the tail is the second
term of a unique target episode `[n - 1, n]`, preceded by a `T`-full term `n - 1 > n₀` and a
`T`-free term `n - 2`. -/
theorem isProperTerm_episode {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} {n₀ n : ℕ}
    (hcut : IsTailCutoff K T n₀) (hn : n₀ < n) (hprop : IsProperTerm K T n) :
    n₀ < n - 1 ∧ IsTargetEpisode K T n₀ (n - 1) n ∧ IsFullTerm K T (n - 1) ∧
      IsFreeTerm K T (n - 2) ∧
      ∀ a b, IsTargetEpisode K T n₀ a b → a ≤ n → n ≤ b → a = n - 1 ∧ b = n := by
  classical
  have hn₀_free : Disjoint (enotsWolleyCapped K n₀).primeFactors T :=
    (isTailCutoff_iff.mp hcut).2.2
  have hn1_nonfree : IsNonfreeTerm K T (n - 1) := by
    by_contra hnot
    have hfree1 : IsFreeTerm K T (n - 1) :=
      not_not.mp fun hnf ↦ hnot (isNonfreeTerm_iff_not_isFreeTerm.mpr hnf)
    exact hprop.not_isFullTerm
      (isFullTerm_of_tail_transition hcut hn hfree1 hprop.isNonfreeTerm)
  have hn1_gt : n₀ < n - 1 := by
    have hne : n - 1 ≠ n₀ := fun heq ↦
      (isNonfreeTerm_iff_not_isFreeTerm.mp (heq ▸ hn1_nonfree)) (isFreeTerm_iff.mpr hn₀_free)
    omega
  have hn2_free : IsFreeTerm K T (n - 2) := by
    let F : Finset ℕ := (Finset.Icc n₀ n).filter (fun j ↦ IsFreeTerm K T j)
    have hF_ne : F.Nonempty :=
      ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        isFreeTerm_iff.mpr hn₀_free⟩⟩
    let m : ℕ := F.max' hF_ne
    have hm_mem := Finset.mem_filter.mp (F.max'_mem hF_ne)
    have hm_bounds := Finset.mem_Icc.mp hm_mem.1
    have hm_free : IsFreeTerm K T m := hm_mem.2
    have hm_ne_n : m ≠ n := fun heq ↦ hprop.not_isFreeTerm (heq ▸ hm_free)
    have hm_ne_n1 : m ≠ n - 1 := fun heq ↦
      (isNonfreeTerm_iff_not_isFreeTerm.mp hn1_nonfree) (heq ▸ hm_free)
    by_contra hnot2
    have hm_ne_n2 : m ≠ n - 2 := fun heq ↦ hnot2 (heq ▸ hm_free)
    have hm_le : m + 3 ≤ n := by omega
    have hm1_non : IsNonfreeTerm K T (m + 1) := by
      refine isNonfreeTerm_iff_not_isFreeTerm.mpr fun hfree ↦ ?_
      have hm1_mem : m + 1 ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfree⟩
      have hle := F.le_max' (m + 1) hm1_mem
      change m + 1 ≤ m at hle
      omega
    have hm1_full : IsFullTerm K T (m + 1) :=
      isFullTerm_of_tail_transition hcut (by omega)
        (by simpa [Nat.add_sub_cancel] using hm_free) hm1_non
    have hm3_free : IsFreeTerm K T (m + 3) := by
      refine isFreeTerm_iff.mpr ?_
      have hdisj := disjoint_primeFactors_enotsWolleyCapped_add_two hK (m + 1)
      simpa [show m + 1 + 2 = m + 3 by omega] using hdisj.mono_right (isFullTerm_iff.mp hm1_full)
    have hm3_mem : m + 3 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, hm3_free⟩
    have hle := F.le_max' (m + 3) hm3_mem
    change m + 3 ≤ m at hle
    omega
  have hn1_full : IsFullTerm K T (n - 1) :=
    isFullTerm_of_tail_transition hcut hn1_gt
      (by simpa [show n - 1 - 1 = n - 2 by omega] using hn2_free) hn1_nonfree
  have hn1_plus_free : IsFreeTerm K T (n + 1) := by
    refine isFreeTerm_iff.mpr ?_
    have hdisj := disjoint_primeFactors_enotsWolleyCapped_add_two hK (n - 1)
    simpa [show n - 1 + 2 = n + 1 by omega] using hdisj.mono_right (isFullTerm_iff.mp hn1_full)
  have hep : IsTargetEpisode K T n₀ (n - 1) n := by
    refine isTargetEpisode_iff.mpr
      ⟨hn1_gt, by omega, by simpa [show n - 1 - 1 = n - 2 by omega] using hn2_free, ?_,
        hn1_plus_free⟩
    intro k hkn1 hkn
    rcases show k = n - 1 ∨ k = n by omega with rfl | rfl
    · exact hn1_nonfree
    · exact hprop.isNonfreeTerm
  refine ⟨hn1_gt, hep, hn1_full, hn2_free, fun a b hep' han hnb ↦ ?_⟩
  rcases episode_length_le_two_and_free_gap hK hcut hep' with ⟨hba1, _, _⟩
  have hnonfree' := (isTargetEpisode_iff.mp hep').2.2.2.1
  have ha_free' := (isTargetEpisode_iff.mp hep').2.2.1
  have ha_eq : a = n - 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle2 : a ≤ n - 2 := by omega
      exact (isNonfreeTerm_iff_not_isFreeTerm.mp (hnonfree' (n - 2) hle2 (by omega))) hn2_free
    · have ha_n : a = n := by omega
      rw [ha_n] at ha_free'
      exact (isNonfreeTerm_iff_not_isFreeTerm.mp hn1_nonfree) ha_free'
  have hb_eq : b = n := by omega
  exact ⟨ha_eq, hb_eq⟩

/-- For `K ≥ 2`, an allowed support `T`, and a tail cutoff `n₀`, infinitely many indices
`n > n₀` in the tail are `T`-full. -/
theorem infinite_fullTerms_tail {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} (hT : IsAllowedSupport K T)
    {n₀ : ℕ} (hcut : IsTailCutoff K T n₀) :
    {n : ℕ | n₀ < n ∧ IsFullTerm K T n}.Infinite := by
  have hT' := isAllowedSupport_iff.mp hT
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpT⟩ := hTne
  have hp_prime : p.Prime := hT'.1 p hpT
  have hp_inf : {m : ℕ | p ∈ (enotsWolleyCapped K m).primeFactors}.Infinite :=
    infinite_mem_primeFactors_enotsWolleyCapped hK hp_prime
  let S_full : Set ℕ := {n : ℕ | n₀ < n ∧ IsFullTerm K T n}
  by_contra hnot
  have hfin : S_full.Finite := Set.not_infinite.mp hnot
  have hsub :
      {m : ℕ | p ∈ (enotsWolleyCapped K m).primeFactors} ⊆
        Set.Iic n₀ ∪ S_full ∪ ((· + 1) '' S_full) := by
    intro m hm
    by_cases hm_gt : n₀ < m
    · have hm_nonfree : IsNonfreeTerm K T m :=
        isNonfreeTerm_iff.mpr ⟨p, Finset.mem_inter.mpr ⟨hm, hpT⟩⟩
      by_cases hm_full : IsFullTerm K T m
      · exact Or.inl (Or.inr ⟨hm_gt, hm_full⟩)
      · have hm_prop : IsProperTerm K T m :=
          isProperTerm_iff_isNonfreeTerm_and_not_isFullTerm.mpr ⟨hm_nonfree, hm_full⟩
        obtain ⟨hm1_gt, _, hm1_full, _⟩ := isProperTerm_episode hK hcut hm_gt hm_prop
        refine Or.inr ⟨m - 1, ⟨hm1_gt, hm1_full⟩, Nat.sub_add_cancel (by omega)⟩
    · exact Or.inl (Or.inl (le_of_not_gt hm_gt))
  exact hp_inf (((Set.finite_Iic n₀).union hfin |>.union (hfin.image (· + 1))).subset hsub)

/-! ### Episode count bound and top-rank impossibility -/

/-- Number of `T`-proper terms among indices `n₀ < n ≤ N`. -/
noncomputable def properTailCount (K : ℕ) (T : Finset ℕ) (n₀ N : ℕ) : ℕ := by
  classical exact ((Finset.Ioc n₀ N).filter (fun n ↦ IsProperTerm K T n)).card

/-- Definitional expansion of `properTailCount`. -/
theorem properTailCount_def (K : ℕ) (T : Finset ℕ) (n₀ N : ℕ) :
    properTailCount K T n₀ N =
      by classical exact ((Finset.Ioc n₀ N).filter (fun n ↦ IsProperTerm K T n)).card :=
  rfl

/-- Number of `T`-full terms among indices `n₀ < n ≤ N`. -/
noncomputable def fullTailCount (K : ℕ) (T : Finset ℕ) (n₀ N : ℕ) : ℕ := by
  classical exact ((Finset.Ioc n₀ N).filter (fun n ↦ IsFullTerm K T n)).card

/-- Definitional expansion of `fullTailCount`. -/
theorem fullTailCount_def (K : ℕ) (T : Finset ℕ) (n₀ N : ℕ) :
    fullTailCount K T n₀ N =
      by classical exact ((Finset.Ioc n₀ N).filter (fun n ↦ IsFullTerm K T n)).card :=
  rfl

/-- Episode count bound: for `K ≥ 2` and a tail cutoff `n₀`, the number of `T`-proper terms in
`(n₀, N]` is at most the number of `T`-full terms in `(n₀, N]`. -/
theorem properTailCount_le_fullTailCount {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ} {n₀ : ℕ}
    (hcut : IsTailCutoff K T n₀) (N : ℕ) :
    properTailCount K T n₀ N ≤ fullTailCount K T n₀ N := by
  classical
  rw [properTailCount_def, fullTailCount_def]
  refine Finset.card_le_card_of_injOn (fun n ↦ n - 1) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hn₀, hnN⟩, hprop⟩ := hn
    obtain ⟨hn1_gt, _, hn1_full, _⟩ := isProperTerm_episode hK hcut hn₀ hprop
    exact ⟨⟨hn1_gt, by omega⟩, hn1_full⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    dsimp only at heq
    omega

/-- Any allowed nonsaturated support `T` for `K ≥ 2` satisfies `2 ≤ T.card < K` and `3 ≤ K`. -/
theorem card_lt_of_isAllowedSupport_of_not_isSaturated {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) (hnot : ¬ IsSaturated K T) :
    2 ≤ T.card ∧ T.card < K ∧ 3 ≤ K := by
  have hT' := isAllowedSupport_iff.mp hT
  have hlt : T.card < K := by
    by_contra hge
    have heq : T.card = K := by omega
    obtain ⟨n₀, hcut⟩ := exists_isTailCutoff_of_not_isSaturated hK hT hnot
    obtain ⟨n, hn_gt, hn_full⟩ := (infinite_fullTerms_tail hK hT hcut).nonempty
    have hcard_le : (enotsWolleyCapped K n).primeFactors.card ≤ T.card := by
      simpa [heq] using primeFactors_enotsWolleyCapped_card_le hK n
    have hsupp : (enotsWolleyCapped K n).primeFactors = T :=
      (Finset.eq_of_subset_of_card_le (isFullTerm_iff.mp hn_full) hcard_le).symm
    have hne := (isFullReturnCutoff_iff.mp (isTailCutoff_iff.mp hcut).2.1).1 n hn_gt
    exact hne hsupp
  exact ⟨hT'.2.1, hlt, by omega⟩

/-- Top-rank saturation: for `K ≥ 2`, every allowed support `T` of maximum rank `T.card = K` is
saturated. -/
theorem isSaturated_of_card_eq {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) (hcard : T.card = K) :
    IsSaturated K T := by
  by_contra hnot
  have hlt := (card_lt_of_isAllowedSupport_of_not_isSaturated hK hT hnot).2.1
  omega

end EnotsWolley
