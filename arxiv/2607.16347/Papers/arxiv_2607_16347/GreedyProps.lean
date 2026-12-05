module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16347.GreedyScan

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

/-!
# Structural Properties of Moore's Greedy Algorithm and Tier Orthogonality

This module formalizes Section 4 and Section 4.1,
together with the three-job non-matroid counterexample, of Dean Matthew Menezes and C. Gregory
Plaxton, *"Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
Implementation"* (`arXiv:2607.16347v1`), under standard Lean axioms:

* **Exchange observation and minimum-work optimality**: `exchange_observation`, `greedyIsShort`,
  `card_eq_rank_of_mem_greedySets`, `mem_bigSubsets_of_mem_greedySets`, and
  `greedyPrefixSets_rank_eq_greedySets`.
* **Acceptance-prefix characterization**: `prefix_eq_shortSubsetsOfCard`
  and `sameProcDist_of_mem_greedyPrefixSets`.
* **Lexicographic characterization**: `lexSubsets`, `mem_lexSubsets_iff`, and
  `greedySets_eq_lexSubsets`.
* **Tier orthogonality**: `tierBases`, `mem_tierBases_iff`,
  `mem_greedySeq_append_singleton_iff`, and `tierOrthog`.
* **Non-matroid counterexample**: `feasibleSubsets_not_matroid`.

## Main declarations

* `exchange_observation`, `greedyIsShort`, `card_eq_rank_of_mem_greedySets`,
  `mem_bigSubsets_of_mem_greedySets`, `greedyPrefixSets_rank_eq_greedySets`.
* `prefix_eq_shortSubsetsOfCard`, `sameProcDist_of_mem_greedyPrefixSets`.
* `lexSubsets`, `mem_lexSubsets_iff`, `greedySets_eq_lexSubsets`.
* `tierBases`, `mem_tierBases_iff`, `mem_greedySeq_append_singleton_iff`, `tierOrthog`.
* `feasibleSubsets_not_matroid`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`, Section 4 `\label{sec:props}`
and Section 4.1 `\label{sec:orthog}`):

* Exchange observation (`main.tex:686–723`): `exchange_observation`.
* Lemma 4.1 (`\label{lem:greedyIsShort}`, `main.tex:725–737`): `greedyIsShort`,
  `card_eq_rank_of_mem_greedySets`, `mem_bigSubsets_of_mem_greedySets`,
  `greedyPrefixSets_rank_eq_greedySets`.
* Lemma 4.2 (`\label{lem:prefix}`, `main.tex:752–783`): `prefix_eq_shortSubsetsOfCard`,
  `sameProcDist_of_mem_greedyPrefixSets`.
* Lexicographic family `\mathrm{lex}(S)` (`main.tex:791–808`): `lexSubsets`,
  `greedySets_eq_lexSubsets`.
* Section 4.1 & Lemma 4.3 (`\label{lem:tierOrthog}`, `main.tex:811–853`): `tierBases`,
  `mem_greedySeq_append_singleton_iff`, `tierOrthog`.
* Three-job non-matroid counterexample (`main.tex:135, 225–227, 1483`):
  `feasibleSubsets_not_matroid`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_16347

/-! ### 1. Exchange Observation and Lemma 4.1 -/

private lemma exists_first_split_of_exists {P : Job → Prop} :
    ∀ {l : List Job}, (∃ α ∈ l, P α) →
      ∃ l₁ : List Job, ∃ αStar : Job, ∃ l₂ : List Job,
        l = l₁ ++ αStar :: l₂ ∧ (∀ β ∈ l₁, ¬ P β) ∧ P αStar
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: as, hex => by
    classical
    by_cases ha : P a
    · exact ⟨[], a, as, rfl, fun _ h ↦ by simp at h, ha⟩
    · have hex' : ∃ α ∈ as, P α := by
        obtain ⟨α, hα, hP⟩ := hex
        rcases List.mem_cons.mp hα with rfl | hα'
        · exact absurd hP ha
        · exact ⟨α, hα', hP⟩
      obtain ⟨l₁, αStar, l₂, hsplit, hnone, hP⟩ := exists_first_split_of_exists hex'
      refine ⟨a :: l₁, αStar, l₂, by simp [hsplit], fun β hβ ↦ ?_, hP⟩
      rcases List.mem_cons.mp hβ with rfl | hβ'
      · exact ha
      · exact hnone β hβ'

private lemma sameProcDist_insert_erase {Y : Finset Job} {αStar βStar : Job}
    (hα : αStar ∉ Y) (hβ : βStar ∈ Y) (hp : αStar.p = βStar.p) :
    SameProcDist Y (insert αStar (Y.erase βStar)) := by
  rw [sameProcDist_iff]
  intro p _
  have hα_not_erase : αStar ∉ Y.erase βStar := fun h ↦ hα (Finset.mem_of_mem_erase h)
  by_cases hqp : βStar.p = p
  · have h1 : tierEq (insert αStar (Y.erase βStar)) p =
        insert αStar (tierEq (Y.erase βStar) p) := by
      ext γ
      simp only [mem_tierEq_iff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h ↦ Or.inr ⟨h, h2⟩,
        fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hp.trans hqp⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    have h2 : tierEq Y p = insert βStar (tierEq (Y.erase βStar) p) := by
      ext γ
      simp only [mem_tierEq_iff, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hγY, hγp⟩ ↦ if hγβ : γ = βStar then Or.inl hγβ
        else Or.inr ⟨⟨hγβ, hγY⟩, hγp⟩, ?_⟩
      rintro (rfl | ⟨⟨_, hγY⟩, hγp⟩)
      · exact ⟨hβ, hqp⟩
      · exact ⟨hγY, hγp⟩
    rw [h1, h2,
      Finset.card_insert_of_notMem fun h ↦ hα_not_erase (mem_tierEq_iff.mp h).1,
      Finset.card_insert_of_notMem fun h ↦ Finset.notMem_erase βStar Y (mem_tierEq_iff.mp h).1]
  · have h1 : tierEq (insert αStar (Y.erase βStar)) p = tierEq (Y.erase βStar) p := by
      ext γ
      simp only [mem_tierEq_iff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun h ↦ hqp (hp.symm.trans (h ▸ h2)), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    have h2 : tierEq Y p = tierEq (Y.erase βStar) p := by
      ext γ
      simp only [mem_tierEq_iff, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ hqp (h ▸ h2), h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [h1, h2]

private lemma exchange_observation_aux {S : Finset Job} {σ σ' : List Job} {Y : Finset Job} {i : ℕ}
    (hσ : σ ∈ sjfSet S) (hpref : σ' <+: σ)
    (hY : Y ∈ shortSubsetsOfCard S i) (hcard : (greedySeq σ').card ≤ i)
    (hnsub : ¬ (greedySeq σ' ⊆ Y)) :
    ∃ αStar ∈ greedySeq σ' \ Y, ∃ βStar ∈ Y \ greedySeq σ',
      αStar.p = βStar.p ∧ insert αStar (Y.erase βStar) ∈ shortSubsetsOfCard S i := by
  classical
  obtain ⟨hsched, hSJF⟩ := mem_sjfSet_iff.mp hσ
  obtain ⟨τ, rfl⟩ := hpref
  obtain ⟨hYmem, hYcard, hYmin⟩ := mem_shortSubsetsOfCard_iff.mp hY
  obtain ⟨hYsub, hYfeas⟩ := mem_feasibleSubsets_iff.mp hYmem
  set X := greedySeq σ'
  have hex_diff : ∃ α ∈ σ', α ∈ symmDiff X Y := by
    obtain ⟨α₀, hα₀X, hα₀Y⟩ := Finset.not_subset.mp hnsub
    exact ⟨α₀, List.mem_toFinset.mp (greedySeq_subset σ' hα₀X),
      Finset.mem_symmDiff.mpr (Or.inl ⟨hα₀X, hα₀Y⟩)⟩
  obtain ⟨σ₁, αStar, σ₂, hsplit, hnone, hαStar_sd⟩ := exists_first_split_of_exists hex_diff
  have hαStar_not_YX : αStar ∉ Y \ X := by
    intro hmem
    obtain ⟨hαStarY, hαStarX⟩ := Finset.mem_sdiff.mp hmem
    have hnodup' : (σ₁ ++ αStar :: σ₂).Nodup := by
      have hnodup_all : (σ₁ ++ αStar :: (σ₂ ++ τ)).Nodup := by
        simpa [hsplit, List.append_assoc] using hsched.nodup
      exact hnodup_all.sublist ((List.Sublist.refl σ₁).append
        (List.Sublist.cons_cons αStar (List.prefix_append σ₂ τ).sublist))
    have hX₁_sub_Y : greedySeq σ₁ ⊆ Y := by
      intro β hβ
      have hβσ₁ : β ∈ σ₁ := List.mem_toFinset.mp (greedySeq_subset σ₁ hβ)
      have hβX : β ∈ X := greedySeq_prefix_subset ⟨αStar :: σ₂, hsplit.symm⟩ hβ
      have hnot_sd := hnone β hβσ₁
      rw [Finset.mem_symmDiff] at hnot_sd
      tauto
    have hfeas_ins : IsFeasible (insert αStar (greedySeq σ₁)) :=
      hYfeas.subset (Finset.insert_subset hαStarY hX₁_sub_Y)
    have hmem_X : αStar ∈ X := by
      change αStar ∈ greedySeq σ'
      rw [hsplit]
      exact (mem_greedySeq_iff_of_split hnodup').mpr hfeas_ins
    exact hαStarX hmem_X
  have hαStar_XY : αStar ∈ X \ Y := by
    rw [Finset.mem_symmDiff] at hαStar_sd
    exact Finset.mem_sdiff.mpr
      (hαStar_sd.resolve_right fun h ↦ hαStar_not_YX (Finset.mem_sdiff.mpr h))
  obtain ⟨hαStarX, hαStarY⟩ := Finset.mem_sdiff.mp hαStar_XY
  have hYX_ne : (Y \ X).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hle := Finset.card_le_card (Finset.insert_subset hαStarX hempty)
    rw [Finset.card_insert_of_notMem hαStarY, hYcard] at hle
    omega
  obtain ⟨βStar, hβStar_YX, hβStar_min⟩ := Finset.exists_min_image (Y \ X) Job.d hYX_ne
  obtain ⟨hβStarY, hβStarX⟩ := Finset.mem_sdiff.mp hβStar_YX
  have hp_le : αStar.p ≤ βStar.p := by
    have hβStar_mem : βStar ∈ σ₁ ++ αStar :: (σ₂ ++ τ) := by
      have hm := (hsched.mem_iff βStar).mpr (hYsub hβStarY)
      simpa [hsplit, List.append_assoc] using hm
    have hβStar_not_σ₁ : βStar ∉ σ₁ := by
      intro hmem
      have hnot_sd := hnone βStar hmem
      rw [Finset.mem_symmDiff] at hnot_sd
      tauto
    have hβStar_ne : βStar ≠ αStar := fun h ↦ hβStarX (h ▸ hαStarX)
    rw [List.mem_append, List.mem_cons] at hβStar_mem
    have hβStar_tail : βStar ∈ σ₂ ++ τ := by
      rcases hβStar_mem with h1 | rfl | h2
      · exact absurd h1 hβStar_not_σ₁
      · exact absurd rfl hβStar_ne
      · exact h2
    have hSJF' : (σ₁ ++ αStar :: (σ₂ ++ τ)).Pairwise (fun u v ↦ u.p ≤ v.p) := by
      simpa [hsplit, List.append_assoc] using isSJF_iff.mp hSJF
    rw [List.pairwise_append, List.pairwise_cons] at hSJF'
    exact hSJF'.2.1.1 βStar hβStar_tail
  have hαStarS : αStar ∈ S :=
    (hsched.mem_iff αStar).mp (List.mem_append_left τ (by simp [hsplit]))
  have hαStar_not_erase : αStar ∉ Y.erase βStar :=
    fun h ↦ hαStarY (Finset.mem_of_mem_erase h)
  let Y' := insert αStar (Y.erase βStar)
  have hY'sub : Y' ⊆ S :=
    Finset.insert_subset hαStarS ((Finset.erase_subset βStar Y).trans hYsub)
  have hY'card : Y'.card = i := by
    have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨βStar, hβStarY⟩
    rw [Finset.card_insert_of_notMem hαStar_not_erase, Finset.card_erase_of_mem hβStarY, hYcard]
    omega
  have hY'feas : IsFeasible Y' := by
    rw [isFeasible_iff_forall_gap]
    intro α hαY'
    by_cases hβd : βStar.d ≤ α.d
    · have hwb_ins : workBefore Y' α.d ≤ αStar.p + workBefore (Y.erase βStar) α.d := by
        by_cases hαd : αStar.d ≤ α.d
        · rw [workBefore_insert_of_le hαStar_not_erase hαd]
        · rw [workBefore_insert_of_gt (not_le.mp hαd)]
          linarith [αStar.hp]
      have hwb_Y : workBefore Y α.d = βStar.p + workBefore (Y.erase βStar) α.d := by
        conv_lhs => rw [← Finset.insert_erase hβStarY]
        exact workBefore_insert_of_le (Finset.notMem_erase βStar Y) hβd
      have hgapY : 0 ≤ gap Y α.d := (feasibleGap Y).2 hYfeas α.d α.hd
      rw [gap_def] at hgapY ⊢
      linarith
    · have hlt : α.d < βStar.d := not_le.mp hβd
      have hfilt_sub : Y'.filter (fun γ ↦ γ.d ≤ α.d) ⊆ X.filter (fun γ ↦ γ.d ≤ α.d) := by
        intro γ hγ
        rw [Finset.mem_filter] at hγ ⊢
        refine ⟨?_, hγ.2⟩
        rcases Finset.mem_insert.mp hγ.1 with rfl | hγ_erase
        · exact hαStarX
        · have hγY : γ ∈ Y := Finset.mem_of_mem_erase hγ_erase
          by_contra hγX
          have hmin := hβStar_min γ (Finset.mem_sdiff.mpr ⟨hγY, hγX⟩)
          linarith
      have hwb_le : workBefore Y' α.d ≤ workBefore X α.d := by
        rw [workBefore_def, workBefore_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun γ _ _ ↦ γ.hp.le
      have hgapX : 0 ≤ gap X α.d := (feasibleGap X).2 (isFeasible_greedySeq σ') α.d α.hd
      rw [gap_def] at hgapX ⊢
      linarith
  have hwork_Y' : work Y' = work Y - βStar.p + αStar.p := by
    rw [work_insert_of_notMem hαStar_not_erase, work_erase_of_mem hβStarY]
    ring
  have hwork_le : work Y ≤ work Y' :=
    hYmin Y' (mem_feasibleSubsets_iff.mpr ⟨hY'sub, hY'feas⟩) hY'card
  have hp_eq : αStar.p = βStar.p := by linarith
  refine ⟨αStar, hαStar_XY, βStar, hβStar_YX, hp_eq, ?_⟩
  rw [mem_shortSubsetsOfCard_iff]
  refine ⟨mem_feasibleSubsets_iff.mpr ⟨hY'sub, hY'feas⟩, hY'card, fun Z hZ hZc ↦ ?_⟩
  have hwork_eq : work Y' = work Y := by linarith
  rw [hwork_eq]
  exact hYmin Z hZ hZc

/-- **Exchange observation** (`main.tex:686–723`): if `σ ∈ sjfSet S`, `σ' <+: σ`,
`Y ∈ shortSubsetsOfCard S i` with `(greedySeq σ').card ≤ i`, and `¬ (greedySeq σ' ⊆ Y)`, then
some `αStar ∈ greedySeq σ' \ Y` and `βStar ∈ Y \ greedySeq σ'` have `αStar.p = βStar.p` and
`insert αStar (Y.erase βStar) ∈ shortSubsetsOfCard S i`. -/
theorem exchange_observation {S : Finset Job} {σ σ' : List Job} {Y : Finset Job} {i : ℕ}
    (hS : IsJobSet S) (hσ : σ ∈ sjfSet S) (hpref : σ' <+: σ)
    (hY : Y ∈ shortSubsetsOfCard S i) (hcard : (greedySeq σ').card ≤ i)
    (hnsub : ¬ (greedySeq σ' ⊆ Y)) :
    ∃ αStar ∈ greedySeq σ' \ Y, ∃ βStar ∈ Y \ greedySeq σ',
      αStar.p = βStar.p ∧ insert αStar (Y.erase βStar) ∈ shortSubsetsOfCard S i := by
  obtain ⟨αStar, hαStar, βStar, hβStar, hp_eq, hY'⟩ :=
    exchange_observation_aux hσ hpref hY hcard hnsub
  have hαStarS : αStar ∈ S :=
    (greedySeq_subset σ').trans (by
      obtain ⟨τ, rfl⟩ := hpref
      rw [← (mem_sjfSet_iff.mp hσ).1.toFinset_eq]
      simp) (Finset.mem_sdiff.mp hαStar).1
  have hYsub : Y ⊆ S := (mem_feasibleSubsets_iff.mp (mem_shortSubsetsOfCard_iff.mp hY).1).1
  have hαStar_id : αStar.id ∉ ids (Y.erase βStar) := by
    rw [mem_ids_iff]
    rintro ⟨γ, hγ, hid⟩
    have hγY : γ ∈ Y := Finset.mem_of_mem_erase hγ
    exact (Finset.mem_sdiff.mp hαStar).2
      ((isJobSet_iff.mp hS αStar hαStarS γ (hYsub hγY) hid.symm) ▸ hγY)
  have hαStar_not_erase : αStar ∉ Y.erase βStar := notMem_of_id_notMem_ids hαStar_id
  refine ⟨αStar, hαStar, βStar, hβStar, hp_eq, ?_⟩
  rw [← Finset.insert_erase (Finset.mem_insert_self αStar (Y.erase βStar)),
    Finset.erase_insert hαStar_not_erase] at hY'
  exact hY'

private lemma exists_short_superset_sameProcDist {S : Finset Job} {σ σ' : List Job} {i : ℕ}
    (hσ : σ ∈ sjfSet S) (hpref : σ' <+: σ) (hcard : (greedySeq σ').card ≤ i) :
    ∀ {k : ℕ} {Y : Finset Job},
      (greedySeq σ' \ Y).card = k → Y ∈ shortSubsetsOfCard S i →
        ∃ Y' ∈ shortSubsetsOfCard S i, greedySeq σ' ⊆ Y' ∧ SameProcDist Y Y' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Y hk hY
    by_cases hsub : greedySeq σ' ⊆ Y
    · exact ⟨Y, hY, hsub, SameProcDist.refl Y⟩
    · obtain ⟨αStar, hαStar, βStar, hβStar, hp_eq, hY₁⟩ :=
        exchange_observation_aux hσ hpref hY hcard hsub
      obtain ⟨hαStarX, hαStarY⟩ := Finset.mem_sdiff.mp hαStar
      obtain ⟨hβStarY, hβStarX⟩ := Finset.mem_sdiff.mp hβStar
      let Y₁ := insert αStar (Y.erase βStar)
      have hsdiff_eq : greedySeq σ' \ Y₁ = (greedySeq σ' \ Y).erase αStar := by
        ext x
        simp only [Y₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun ⟨hxX, hnot⟩ ↦ ⟨fun h ↦ hnot (Or.inl h), hxX,
            fun hxY ↦ hnot (Or.inr ⟨fun h ↦ hβStarX (h ▸ hxX), hxY⟩)⟩, ?_⟩
        rintro ⟨hx_ne, hxX, hx_not_Y⟩
        exact ⟨hxX, fun h ↦ h.elim hx_ne fun ⟨_, hxY⟩ ↦ hx_not_Y hxY⟩
      have hlt : (greedySeq σ' \ Y₁).card < k := by
        rw [hsdiff_eq, ← hk]
        exact Finset.card_erase_lt_of_mem hαStar
      obtain ⟨Y', hY', hsub', hdist'⟩ := ih _ hlt rfl hY₁
      exact ⟨Y', hY', hsub', (sameProcDist_insert_erase hαStarY hβStarY hp_eq).trans hdist'⟩

private lemma exists_short_superset_of_jobSet {S : Finset Job} {σ σ' : List Job} {i : ℕ}
    (hS : IsJobSet S) (hσ : σ ∈ sjfSet S) (hpref : σ' <+: σ)
    (hcard : (greedySeq σ').card ≤ i) (Y : Finset Job) (hY : Y ∈ shortSubsetsOfCard S i) :
    ∃ Y' ∈ shortSubsetsOfCard S i, greedySeq σ' ⊆ Y' ∧ SameProcDist Y Y' := by
  by_cases hsub : greedySeq σ' ⊆ Y
  · exact ⟨Y, hY, hsub, SameProcDist.refl Y⟩
  · obtain ⟨αStar, hαStar, βStar, hβStar, hp_eq, hY₁⟩ :=
      exchange_observation hS hσ hpref hY hcard hsub
    obtain ⟨Y', hY', hsub', hdist'⟩ :=
      exists_short_superset_sameProcDist hσ hpref hcard rfl hY₁
    exact ⟨Y', hY', hsub', (sameProcDist_insert_erase (Finset.mem_sdiff.mp hαStar).2
      (Finset.mem_sdiff.mp hβStar).1 hp_eq).trans hdist'⟩

/-- **Lemma 4.1**: every greedy output on an SJF schedule of a
job-set `S` belongs to `shortSubsets S`. -/
theorem greedyIsShort {S : Finset Job} (hS : IsJobSet S) :
    greedySets S ⊆ shortSubsets S := by
  intro X hX
  obtain ⟨σ, hσ, rfl⟩ := mem_greedySets_iff.mp hX
  have hsched := (mem_sjfSet_iff.mp hσ).1
  have hcard : (greedySeq σ).card ≤ rank S :=
    card_le_rank (greedySeq_mem_feasibleSubsets hsched)
  obtain ⟨Y, hY⟩ := shortSubsets_nonempty S
  rw [shortSubsets_eq_shortSubsetsOfCard] at hY
  obtain ⟨Y', hY', hsub', _⟩ :=
    exists_short_superset_of_jobSet hS hσ (List.prefix_refl σ) hcard Y hY
  rw [← shortSubsets_eq_shortSubsetsOfCard] at hY'
  obtain ⟨hY'big, _⟩ := mem_shortSubsets_iff.mp hY'
  obtain ⟨hY'mem, _⟩ := mem_bigSubsets_iff.mp hY'big
  obtain ⟨hY'sub, hY'feas⟩ := mem_feasibleSubsets_iff.mp hY'mem
  rw [eq_of_greedySeq_subset_of_isFeasible hsched hsub' hY'sub hY'feas]
  exact hY'

/-- Every greedy output in `greedySets S` has cardinality `rank S`. -/
theorem card_eq_rank_of_mem_greedySets {S X : Finset Job} (hS : IsJobSet S)
    (hX : X ∈ greedySets S) : X.card = rank S :=
  (mem_bigSubsets_iff.mp (mem_shortSubsets_iff.mp (greedyIsShort hS hX)).1).2

/-- Every greedy output in `greedySets S` belongs to `bigSubsets S`. -/
theorem mem_bigSubsets_of_mem_greedySets {S X : Finset Job} (hS : IsJobSet S)
    (hX : X ∈ greedySets S) : X ∈ bigSubsets S :=
  (mem_shortSubsets_iff.mp (greedyIsShort hS hX)).1

/-- `greedyPrefixSets S (rank S) = greedySets S` (`main.tex:750`). -/
theorem greedyPrefixSets_rank_eq_greedySets {S : Finset Job} (hS : IsJobSet S) :
    greedyPrefixSets S (rank S) = greedySets S := by
  ext X
  simp only [mem_greedyPrefixSets_iff, mem_greedySets_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hcard : (greedySeq σ).card = rank S :=
      card_eq_rank_of_mem_greedySets hS (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩)
    exact ⟨σ, hσ, greedyPrefix_eq_self (mem_sjfSet_iff.mp hσ).1.nodup (le_of_eq hcard)⟩
  · rintro ⟨σ, hσ, rfl⟩
    have hcard : (greedySeq σ).card = rank S :=
      card_eq_rank_of_mem_greedySets hS (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩)
    exact ⟨σ, hσ, (greedyPrefix_eq_self (mem_sjfSet_iff.mp hσ).1.nodup (le_of_eq hcard)).symm⟩

/-! ### 2. Lemma 4.2: Acceptance Prefixes and Minimum-Work `i`-Subsets -/

private noncomputable def mergeFavorLeft : List Job → List Job → List Job
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.p ≤ y.p then x :: mergeFavorLeft xs (y :: ys)
    else y :: mergeFavorLeft (x :: xs) ys

private lemma mergeFavorLeft_perm :
    ∀ (xs ys : List Job), (mergeFavorLeft xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeFavorLeft]
  | x :: xs, [] => by simp [mergeFavorLeft]
  | x :: xs, y :: ys => by
    simp only [mergeFavorLeft]
    split_ifs
    · exact (mergeFavorLeft_perm xs (y :: ys)).cons x
    · exact ((mergeFavorLeft_perm (x :: xs) ys).cons y).trans (List.perm_middle.symm)

private lemma isSJF_mergeFavorLeft :
    ∀ {xs ys : List Job}, IsSJF xs → IsSJF ys → IsSJF (mergeFavorLeft xs ys)
  | [], ys, _, hys => by simpa [mergeFavorLeft] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeFavorLeft] using hxs
  | x :: xs, y :: ys, hxs, hys => by
    simp only [mergeFavorLeft]
    rw [isSJF_iff, List.pairwise_cons] at hxs hys
    split_ifs with hxy
    · rw [isSJF_iff, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, isSJF_iff.mp (isSJF_mergeFavorLeft (isSJF_iff.mpr hxs.2)
        (isSJF_iff.mpr (List.pairwise_cons.mpr hys)))⟩
      have hmem := (mergeFavorLeft_perm xs (y :: ys)).mem_iff.mp hz
      rw [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hzxs | rfl | hzys
      · exact hxs.1 z hzxs
      · exact hxy
      · exact hxy.trans (hys.1 z hzys)
    · have hyx : y.p ≤ x.p := (not_le.mp hxy).le
      rw [isSJF_iff, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, isSJF_iff.mp (isSJF_mergeFavorLeft
        (isSJF_iff.mpr (List.pairwise_cons.mpr hxs)) (isSJF_iff.mpr hys.2))⟩
      have hmem := (mergeFavorLeft_perm (x :: xs) ys).mem_iff.mp hz
      rw [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hzxs) | hzys
      · exact hyx
      · exact hyx.trans (hxs.1 z hzxs)
      · exact hys.1 z hzys

private lemma mergeFavorLeft_left_before_right :
    ∀ {xs ys σ₁ σ₂ : List Job} {x y : Job},
      IsSJF xs → Disjoint xs.toFinset ys.toFinset →
      x ∈ xs → y ∈ ys → x.p ≤ y.p →
      mergeFavorLeft xs ys = σ₁ ++ y :: σ₂ → x ∈ σ₁
  | [], _, _, _, _, _, _, _, hx, _, _, _ => by simp at hx
  | _ :: _, [], _, _, _, _, _, _, _, hy, _, _ => by simp at hy
  | a :: as, b :: bs, σ₁, σ₂, x, y, hxs, hdisj, hx, hy, hxy, hsplit => by
    simp only [mergeFavorLeft] at hsplit
    rw [isSJF_iff, List.pairwise_cons] at hxs
    split_ifs at hsplit with hab
    · have hay : a ≠ y := fun h ↦
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr List.mem_cons_self)
          (List.mem_toFinset.mpr (h ▸ hy))
      cases σ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsplit
        exact absurd hsplit.1 hay
      | cons c σ₁' =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        rcases List.mem_cons.mp hx with rfl | hxas
        · rw [← hsplit.1]
          exact List.mem_cons_self
        · have hdisj' : Disjoint as.toFinset (b :: bs).toFinset :=
            hdisj.mono_left (fun z hz ↦ by simp [List.mem_toFinset.mp hz])
          exact List.mem_cons_of_mem c
            (mergeFavorLeft_left_before_right (isSJF_iff.mpr hxs.2) hdisj' hxas hy hxy hsplit.2)
    · have hax : a.p ≤ x.p := (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl) (hxs.1 x)
      have hby : b ≠ y := fun h ↦ hab (hax.trans (hxy.trans (h ▸ le_rfl)))
      have hybs : y ∈ bs := (List.mem_cons.mp hy).resolve_left hby.symm
      cases σ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsplit
        exact absurd hsplit.1 hby
      | cons c σ₁' =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        have hdisj' : Disjoint (a :: as).toFinset bs.toFinset :=
          hdisj.mono_right (fun z hz ↦ by simp [List.mem_toFinset.mp hz])
        exact List.mem_cons_of_mem c
          (mergeFavorLeft_left_before_right (isSJF_iff.mpr (List.pairwise_cons.mpr hxs))
            hdisj' hx hybs hxy hsplit.2)

private lemma greedyAcceptedAux_append (X : Finset Job) (σ₁ σ₂ : List Job) :
    greedyAcceptedAux X (σ₁ ++ σ₂) =
      greedyAcceptedAux X σ₁ ++ greedyAcceptedAux (greedySeqAux X σ₁) σ₂ := by
  induction σ₁ generalizing X with
  | nil => simp [greedyAcceptedAux_nil, greedySeqAux_nil]
  | cons a as ih =>
    rw [List.cons_append, greedyAcceptedAux_cons, greedyAcceptedAux_cons, greedySeqAux_cons]
    split_ifs
    · rw [ih, List.cons_append]
    · exact ih X

private lemma greedyAccepted_append (σ₁ σ₂ : List Job) :
    greedyAccepted (σ₁ ++ σ₂) =
      greedyAccepted σ₁ ++ greedyAcceptedAux (greedySeq σ₁) σ₂ := by
  rw [greedyAccepted_def, greedyAccepted_def, greedySeq_def]
  exact greedyAcceptedAux_append ∅ σ₁ σ₂

private lemma tierLt_greedyPrefix_eq_of_lt {σ : List Job} (hnodup : σ.Nodup) (hSJF : IsSJF σ)
    {i : ℕ} (hi : i ≤ (greedySeq σ).card) {p : ℝ} (hlt : (tierLt (greedyPrefix σ i) p).card < i) :
    tierLt (greedySeq σ) p = tierLt (greedyPrefix σ i) p := by
  refine Finset.Subset.antisymm ?_ (fun γ hγ ↦ ?_)
  · intro γ hγ
    obtain ⟨hγG, hγp⟩ := mem_tierLt_iff.mp hγ
    rw [← toFinset_greedyAccepted hnodup, List.mem_toFinset] at hγG
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hγG
    rw [mem_tierLt_iff]
    refine ⟨?_, hγp⟩
    rw [greedyPrefix_def, List.mem_toFinset]
    by_cases hki : k < i
    · exact List.mem_iff_getElem.mpr
        ⟨k, by rw [List.length_take]; exact lt_min hki hk, List.getElem_take⟩
    · exfalso
      have hik : i ≤ k := not_lt.mp hki
      have hSJF_acc : IsSJF (greedyAccepted σ) := hSJF.sublist (greedyAccepted_sublist σ)
      have htake_len : ((greedyAccepted σ).take i).length = i := by
        rw [List.length_take, length_greedyAccepted hnodup, min_eq_left hi]
      have hsub_all : ((greedyAccepted σ).take i).toFinset ⊆ tierLt (greedyPrefix σ i) p := by
        intro β hβ
        rw [List.mem_toFinset] at hβ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hβ
        have hji : j < i := htake_len ▸ hj
        have hjk : j < k := lt_of_lt_of_le hji hik
        rw [mem_tierLt_iff, greedyPrefix_def]
        refine ⟨List.mem_toFinset.mpr (List.getElem_mem hj), ?_⟩
        rw [List.getElem_take]
        exact (List.pairwise_iff_getElem.mp (isSJF_iff.mp hSJF_acc) j k
          (lt_trans hjk hk) hk hjk).trans_lt hγp
      have hnodup_take : ((greedyAccepted σ).take i).Nodup :=
        (nodup_greedyAccepted hnodup).sublist (List.take_sublist i _)
      have hcard_le := Finset.card_le_card hsub_all
      rw [List.toFinset_card_of_nodup hnodup_take, htake_len] at hcard_le
      omega
  · obtain ⟨hγ1, hγ2⟩ := mem_tierLt_iff.mp hγ
    exact mem_tierLt_iff.mpr ⟨greedyPrefix_subset_greedySeq hnodup i hγ1, hγ2⟩

private lemma greedyPrefix_mem_short_and_sameProcDist {S Y : Finset Job} (hS : IsJobSet S)
    {σ : List Job} (hσ : σ ∈ sjfSet S) {i : ℕ} (hi : i ≤ rank S)
    (hY : Y ∈ shortSubsetsOfCard S i) :
    greedyPrefix σ i ∈ shortSubsetsOfCard S i ∧ SameProcDist Y (greedyPrefix σ i) := by
  have hsched := (mem_sjfSet_iff.mp hσ).1
  have hcard_rank : (greedySeq σ).card = rank S :=
    card_eq_rank_of_mem_greedySets hS (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩)
  have hi_card : i ≤ (greedySeq σ).card := hcard_rank ▸ hi
  obtain ⟨σ', hpref, heq⟩ := exists_prefix_greedySeq_eq_greedyPrefix hsched.nodup hi_card
  obtain ⟨Y', hY', hsub', hdist⟩ := exists_short_superset_sameProcDist hσ hpref
    (by rw [heq, card_greedyPrefix hsched.nodup hi_card]) rfl hY
  rw [heq] at hsub'
  have heq_Y' : greedyPrefix σ i = Y' := Finset.eq_of_subset_of_card_le hsub'
    (by rw [(mem_shortSubsetsOfCard_iff.mp hY').2.1, card_greedyPrefix hsched.nodup hi_card])
  rw [← heq_Y'] at hY' hdist
  exact ⟨hY', hdist⟩

/-- **Lemma 4.2**: for any job-set `S` and `i ≤ rank S`,
`greedyPrefixSets S i = shortSubsetsOfCard S i`. -/
theorem prefix_eq_shortSubsetsOfCard {S : Finset Job} (hS : IsJobSet S) {i : ℕ}
    (hi : i ≤ rank S) :
    greedyPrefixSets S i = shortSubsetsOfCard S i := by
  ext Z
  constructor
  · rw [mem_greedyPrefixSets_iff]
    rintro ⟨σ, hσ, rfl⟩
    obtain ⟨Y₀, hY₀⟩ := shortSubsetsOfCard_nonempty hi
    exact (greedyPrefix_mem_short_and_sameProcDist hS hσ hi hY₀).1
  · rw [mem_shortSubsetsOfCard_iff]
    intro hY_raw
    have hY : Z ∈ shortSubsetsOfCard S i := mem_shortSubsetsOfCard_iff.mpr hY_raw
    obtain ⟨hYmem, hYcard, _⟩ := hY_raw
    obtain ⟨hYsub, hYfeas⟩ := mem_feasibleSubsets_iff.mp hYmem
    let xs := Scheduling.eddSort Job.p Z.toList
    let ys := Scheduling.eddSort Job.p (S \ Z).toList
    let σ := mergeFavorLeft xs ys
    have hxs_perm : xs.Perm Z.toList := Scheduling.eddSort_perm Job.p Z.toList
    have hys_perm : ys.Perm (S \ Z).toList := Scheduling.eddSort_perm Job.p (S \ Z).toList
    have hσ_nodup : σ.Nodup := by
      rw [(mergeFavorLeft_perm xs ys).nodup_iff, List.nodup_append]
      refine ⟨(Finset.nodup_toList Z).perm hxs_perm.symm,
        (Finset.nodup_toList (S \ Z)).perm hys_perm.symm, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      have hxZ : x ∈ Z := Finset.mem_toList.mp (hxs_perm.mem_iff.mp hx)
      have hxSZ : x ∈ S \ Z := Finset.mem_toList.mp (hys_perm.mem_iff.mp hy)
      exact (Finset.mem_sdiff.mp hxSZ).2 hxZ
    have hσ_perm : σ.Perm S.toList := by
      refine (List.perm_ext_iff_of_nodup hσ_nodup (Finset.nodup_toList S)).mpr fun α ↦ ?_
      rw [(mergeFavorLeft_perm xs ys).mem_iff, List.mem_append, hxs_perm.mem_iff,
        hys_perm.mem_iff, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList,
        Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h ↦ hYsub h) fun h ↦ h.1,
        fun h ↦ if hZ : α ∈ Z then Or.inl hZ else Or.inr ⟨h, hZ⟩⟩
    have hsched : IsSchedule S σ := isSchedule_iff_perm_toList.mpr hσ_perm
    have hSJF : IsSJF σ :=
      isSJF_mergeFavorLeft (by rw [isSJF_def]; exact Scheduling.isEDD_eddSort Job.p Z.toList)
        (by rw [isSJF_def]; exact Scheduling.isEDD_eddSort Job.p (S \ Z).toList)
    have hσ : σ ∈ sjfSet S := mem_sjfSet_iff.mpr ⟨hsched, hSJF⟩
    have hcard_rank : (greedySeq σ).card = rank S :=
      card_eq_rank_of_mem_greedySets hS (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩)
    have hi_card : i ≤ (greedySeq σ).card := hcard_rank ▸ hi
    set X := greedyPrefix σ i
    have hdist : SameProcDist Z X :=
      (greedyPrefix_mem_short_and_sameProcDist hS hσ hi hY).2
    suffices hXZ : X = Z from mem_greedyPrefixSets_iff.mpr ⟨σ, hσ, hXZ.symm⟩
    by_contra hne
    let D : Finset ℝ := (symmDiff X Z).image Job.p
    have hDne : D.Nonempty := by
      have hsd_ne : (symmDiff X Z).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        apply hne
        ext x
        have hx := Finset.ext_iff.mp h x
        simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hx
        tauto
      obtain ⟨γ, hγ⟩ := hsd_ne
      exact ⟨γ.p, Finset.mem_image_of_mem _ hγ⟩
    let p := D.min' hDne
    have hlt_eq : ∀ q < p, tierEq X q = tierEq Z q := by
      intro q hqp
      ext γ
      simp only [mem_tierEq_iff]
      refine ⟨fun ⟨hγX, hγq⟩ ↦ ⟨?_, hγq⟩, fun ⟨hγZ, hγq⟩ ↦ ⟨?_, hγq⟩⟩
      · by_contra hγZ
        exact (not_le_of_gt hqp) (Finset.min'_le D q
          (hγq ▸ Finset.mem_image_of_mem _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hγX, hγZ⟩))))
      · by_contra hγX
        exact (not_le_of_gt hqp) (Finset.min'_le D q
          (hγq ▸ Finset.mem_image_of_mem _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hγZ, hγX⟩))))
    have htierLt_eq : tierLt X p = tierLt Z p := by
      ext γ
      simp only [mem_tierLt_iff]
      refine ⟨fun ⟨hγX, hγp⟩ ↦ ⟨?_, hγp⟩, fun ⟨hγZ, hγp⟩ ↦ ⟨?_, hγp⟩⟩
      · exact (mem_tierEq_iff.mp (hlt_eq γ.p hγp ▸ mem_tierEq_iff.mpr ⟨hγX, rfl⟩)).1
      · exact (mem_tierEq_iff.mp ((hlt_eq γ.p hγp).symm ▸ mem_tierEq_iff.mpr ⟨hγZ, rfl⟩)).1
    obtain ⟨γ₀, hγ₀_sd, hγ₀p⟩ := Finset.mem_image.mp (Finset.min'_mem D hDne)
    have htierEq_pos : 0 < (tierEq Z p).card := by
      rcases Finset.mem_symmDiff.mp hγ₀_sd with ⟨hγ₀X, _⟩ | ⟨hγ₀Z, _⟩
      · rw [hdist.tierEq_card_eq p]
        exact Finset.card_pos.mpr ⟨γ₀, mem_tierEq_iff.mpr ⟨hγ₀X, hγ₀p⟩⟩
      · exact Finset.card_pos.mpr ⟨γ₀, mem_tierEq_iff.mpr ⟨hγ₀Z, hγ₀p⟩⟩
    have htierLt_lt_i : (tierLt X p).card < i := by
      rw [htierLt_eq]
      have hle := Finset.card_le_card
        (Finset.union_subset (tierLt_subset Z p) (tierEq_subset Z p))
      rw [Finset.card_union_of_disjoint (disjoint_tierLt_tierEq Z p), hYcard] at hle
      omega
    have htierLt_G_sub_Z : tierLt (greedySeq σ) p ⊆ Z := by
      rw [tierLt_greedyPrefix_eq_of_lt hsched.nodup hSJF hi_card htierLt_lt_i, htierLt_eq]
      exact tierLt_subset Z p
    have htierEq_sub : tierEq Z p ⊆ tierEq X p := by
      intro α hα
      obtain ⟨hαZ, hαp⟩ := mem_tierEq_iff.mp hα
      rw [mem_tierEq_iff]
      refine ⟨?_, hαp⟩
      have hασ : α ∈ σ := (hsched.mem_iff α).mpr (hYsub hαZ)
      obtain ⟨σ₁, b, σ₂, hsplit, hnot_mem, hb⟩ :=
        exists_first_split_of_exists (P := fun z ↦ z = α) ⟨α, hασ, rfl⟩
      have hsplit' : σ = σ₁ ++ α :: σ₂ := hb ▸ hsplit
      have hσ₁_prop : ∀ β ∈ σ₁, β.p < p ∨ β ∈ Z := by
        intro β hβσ₁
        have hβS : β ∈ S := (hsched.mem_iff β).mp (by simp [hsplit', hβσ₁])
        have hβ_le : β.p ≤ p := by
          have hSJF' := isSJF_iff.mp hSJF
          rw [hsplit', List.pairwise_append, List.pairwise_cons] at hSJF'
          exact hαp ▸ hSJF'.2.2 β hβσ₁ α List.mem_cons_self
        rcases lt_or_eq_of_le hβ_le with hlt | heq
        · exact Or.inl hlt
        · right
          by_contra hβZ
          have hdisj_xy : Disjoint xs.toFinset ys.toFinset := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            have hzZ : z ∈ Z :=
              Finset.mem_toList.mp (hxs_perm.mem_iff.mp (List.mem_toFinset.mp hz1))
            have hzSZ : z ∈ S \ Z :=
              Finset.mem_toList.mp (hys_perm.mem_iff.mp (List.mem_toFinset.mp hz2))
            exact (Finset.mem_sdiff.mp hzSZ).2 hzZ
          obtain ⟨σ₁', σ₂', hβ_split⟩ := List.append_of_mem hβσ₁
          have hσ_β : mergeFavorLeft xs ys = σ₁' ++ β :: (σ₂' ++ α :: σ₂) := by
            have h1 : σ = σ₁' ++ β :: (σ₂' ++ α :: σ₂) := by
              simpa [hβ_split, List.append_assoc] using hsplit'
            exact h1
          have hα_in_σ₁' := mergeFavorLeft_left_before_right
            (by rw [isSJF_def]; exact Scheduling.isEDD_eddSort Job.p Z.toList) hdisj_xy
            (hxs_perm.mem_iff.mpr (Finset.mem_toList.mpr hαZ))
            (hys_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hβS, hβZ⟩)))
            (le_of_eq (hαp.trans heq.symm)) hσ_β
          exact hnot_mem α (hβ_split ▸ List.mem_append_left _ hα_in_σ₁') rfl
      have hG₁_sub_Z : greedySeq σ₁ ⊆ Z := by
        intro β hβ
        rcases hσ₁_prop β (List.mem_toFinset.mp (greedySeq_subset σ₁ hβ)) with hlt | hmemZ
        · exact htierLt_G_sub_Z (mem_tierLt_iff.mpr
            ⟨greedySeq_prefix_subset ⟨α :: σ₂, hsplit'.symm⟩ hβ, hlt⟩)
        · exact hmemZ
      have hnodup' : (σ₁ ++ α :: σ₂).Nodup := hsplit' ▸ hsched.nodup
      have hα_not_G₁ : α ∉ greedySeq σ₁ := by
        rw [List.nodup_append] at hnodup'
        intro hmem
        exact hnodup'.2.2 α (List.mem_toFinset.mp (greedySeq_subset σ₁ hmem))
          α List.mem_cons_self rfl
      have hins_sub : insert α (greedySeq σ₁) ⊆ Z := Finset.insert_subset hαZ hG₁_sub_Z
      have hfeas_ins : IsFeasible (insert α (greedySeq σ₁)) := hYfeas.subset hins_sub
      have hcard_lt : (greedySeq σ₁).card < i := by
        have hle := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hα_not_G₁, hYcard] at hle
        omega
      have hacc_eq : greedyAccepted σ =
          greedyAccepted σ₁ ++ α :: greedyAcceptedAux (insert α (greedySeq σ₁)) σ₂ := by
        rw [hsplit', greedyAccepted_append, greedyAcceptedAux_cons,
          ite_eq_left_iff.mpr fun h ↦ absurd hfeas_ins h]
      change α ∈ greedyPrefix σ i
      rw [greedyPrefix_def, List.mem_toFinset, hacc_eq]
      refine List.mem_iff_getElem.mpr ⟨(greedyAccepted σ₁).length, ?_, ?_⟩
      · rw [List.length_take]
        have hlen1 : (greedyAccepted σ₁).length = (greedySeq σ₁).card :=
          length_greedyAccepted (List.nodup_append.mp hnodup').1
        have hlen_all :
            (greedyAccepted σ₁ ++ α :: greedyAcceptedAux (insert α (greedySeq σ₁)) σ₂).length =
              (greedyAccepted σ).length := by rw [hacc_eq]
        rw [hlen_all, length_greedyAccepted hsched.nodup]
        omega
      · rw [List.getElem_take, List.getElem_append_right (le_refl _)]
        simp
    have htierEq_eq : tierEq Z p = tierEq X p :=
      Finset.eq_of_subset_of_card_le htierEq_sub (le_of_eq (hdist.tierEq_card_eq p).symm)
    have hγ₀_not_sd : γ₀ ∉ symmDiff X Z := by
      rw [Finset.mem_symmDiff]
      have hmem_eq : γ₀ ∈ tierEq X p ↔ γ₀ ∈ tierEq Z p := by rw [htierEq_eq]
      simp only [mem_tierEq_iff, hγ₀p] at hmem_eq
      tauto
    exact hγ₀_not_sd hγ₀_sd

/-- Every two job-sets in `greedyPrefixSets S i` (`i ≤ rank S`) have the same processing-time
distribution (`SameProcDist`). -/
theorem sameProcDist_of_mem_greedyPrefixSets {S X Y : Finset Job} (hS : IsJobSet S) {i : ℕ}
    (hi : i ≤ rank S) (hX : X ∈ greedyPrefixSets S i) (hY : Y ∈ greedyPrefixSets S i) :
    SameProcDist X Y := by
  rw [prefix_eq_shortSubsetsOfCard hS hi] at hY
  obtain ⟨σ, hσ, rfl⟩ := mem_greedyPrefixSets_iff.mp hX
  exact (greedyPrefix_mem_short_and_sameProcDist hS hσ hi hY).2.symm

/-! ### 3. Lexicographic Characterization (`\mathrm{lex}(S)`) -/

/-- Family `\mathrm{lex}(S)` of feasible subsets of `S` maximizing `|(X^{\le p})|` simultaneously
for every positive real `p` (`main.tex:791–796`). -/
def lexSubsets (S : Finset Job) : Set (Finset Job) :=
  {X ∈ feasibleSubsets S |
    ∀ Y ∈ feasibleSubsets S, ∀ p : ℝ, 0 < p → (tierLe Y p).card ≤ (tierLe X p).card}

@[simp, grind =] theorem mem_lexSubsets_iff {S X : Finset Job} :
    X ∈ lexSubsets S ↔
      X ∈ feasibleSubsets S ∧
        ∀ Y ∈ feasibleSubsets S, ∀ p : ℝ, 0 < p → (tierLe Y p).card ≤ (tierLe X p).card := by
  rfl

private lemma sjf_eq_filter_le_append_gt {p : ℝ} :
    ∀ {σ : List Job}, IsSJF σ →
      σ = σ.filter (fun α ↦ α.p ≤ p) ++ σ.filter (fun α ↦ ¬ (α.p ≤ p))
  | [], _ => rfl
  | a :: as, hSJF => by
    rw [isSJF_iff, List.pairwise_cons] at hSJF
    by_cases hap : a.p ≤ p
    · rw [List.filter_cons_of_pos (by simpa using hap),
        List.filter_cons_of_neg (by simpa using hap), List.cons_append]
      congr 1
      exact sjf_eq_filter_le_append_gt (isSJF_iff.mpr hSJF.2)
    · have hnone : as.filter (fun b ↦ b.p ≤ p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact hap ((hSJF.1 b hb).trans (of_decide_eq_true hbp))
      have hall : as.filter (fun b ↦ ¬ (b.p ≤ p)) = as := by
        rw [List.filter_eq_self]
        intro b hb
        simp only [decide_eq_true_eq]
        exact fun hbp ↦ hap ((hSJF.1 b hb).trans hbp)
      rw [List.filter_cons_of_neg (by simpa using hap),
        List.filter_cons_of_pos (by simpa using hap), hnone, hall, List.nil_append]

private lemma tierLe_greedySeq_of_isSJF {σ : List Job} (hSJF : IsSJF σ) (p : ℝ) :
    tierLe (greedySeq σ) p = greedySeq (σ.filter (fun α ↦ α.p ≤ p)) := by
  have hsplit := sjf_eq_filter_le_append_gt (p := p) hSJF
  set σ₁ := σ.filter (fun α ↦ α.p ≤ p)
  set σ₂ := σ.filter (fun α ↦ ¬ (α.p ≤ p))
  conv_lhs => rw [hsplit, greedySeq_append]
  ext α
  simp only [mem_tierLe_iff]
  constructor
  · rintro ⟨hαG, hαp⟩
    rcases Finset.mem_union.mp (greedySeqAux_subset_union (greedySeq σ₁) σ₂ hαG) with h1 | h2
    · exact h1
    · rw [List.mem_toFinset, List.mem_filter] at h2
      exact absurd hαp (of_decide_eq_true h2.2)
  · intro hα₁
    have hα_mem : α ∈ σ₁ := List.mem_toFinset.mp (greedySeq_subset σ₁ hα₁)
    rw [List.mem_filter] at hα_mem
    exact ⟨subset_greedySeqAux (greedySeq σ₁) σ₂ hα₁, of_decide_eq_true hα_mem.2⟩

private lemma card_tierLe_take_eddSort {l : List Job} (hnodup : l.Nodup) (hSJF : IsSJF l)
    {m : ℕ} (hm : m ≤ l.length) (p : ℝ) :
    (tierLe ((l.take m).toFinset) p).card = min m (tierLe l.toFinset p).card := by
  have htake_nodup : (l.take m).Nodup := hnodup.sublist (List.take_sublist m l)
  have hfilter_take : ((l.take m).filter (fun α ↦ α.p ≤ p)).toFinset =
      tierLe ((l.take m).toFinset) p := by
    ext α; simp [mem_tierLe_iff]
  have hfilter_all : (l.filter (fun α ↦ α.p ≤ p)).toFinset = tierLe l.toFinset p := by
    ext α; simp [mem_tierLe_iff]
  rw [← hfilter_take, ← hfilter_all,
    List.toFinset_card_of_nodup (htake_nodup.filter _),
    List.toFinset_card_of_nodup (hnodup.filter _)]
  clear htake_nodup hfilter_take hfilter_all
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => simp
    | succ k => exact absurd hm (Nat.not_succ_le_zero k)
  | cons a as ih =>
    rw [isSJF_iff, List.pairwise_cons] at hSJF
    rw [List.nodup_cons] at hnodup
    cases m with
    | zero => simp
    | succ k =>
      rw [List.length_cons, Nat.succ_le_succ_iff] at hm
      by_cases hap : a.p ≤ p
      · simp only [List.take_succ_cons, List.filter_cons, decide_eq_true_eq, hap, ↓reduceIte,
          List.length_cons, Nat.succ_min_succ]
        exact congrArg (· + 1) (ih hnodup.2 (isSJF_iff.mpr hSJF.2) hm)
      · have hnone : as.filter (fun b ↦ b.p ≤ p) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb hbp
          exact hap ((hSJF.1 b hb).trans (of_decide_eq_true hbp))
        have hnone_take : (as.take k).filter (fun b ↦ b.p ≤ p) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb hbp
          exact hap ((hSJF.1 b (List.mem_of_mem_take hb)).trans (of_decide_eq_true hbp))
        simp only [List.take_succ_cons, List.filter_cons, decide_eq_true_eq, hap, ↓reduceIte,
          hnone_take, hnone, List.length_nil, Nat.min_zero]

private lemma work_le_of_tierLe_card_le :
    ∀ {P : Finset ℝ} {A B : Finset Job},
      (A ∪ B).image Job.p ⊆ P → A.card = B.card →
      (∀ p ∈ P, (tierLe B p).card ≤ (tierLe A p).card) →
      work A ≤ work B := by
  intro P
  induction P using Finset.strongInduction with
  | H P ih =>
    intro A B hP hcard hle
    by_cases hPne : P.Nonempty
    · let pMax := P.max' hPne
      have hpMax_mem : pMax ∈ P := Finset.max'_mem P hPne
      have h_le_max : ∀ Z : Finset Job, Z.image Job.p ⊆ P → tierLe Z pMax = Z := by
        intro Z hZP
        ext γ
        simp only [mem_tierLe_iff, and_iff_left_iff_imp]
        intro hγ
        exact Finset.le_max' P γ.p (hZP (Finset.mem_image_of_mem _ hγ))
      have hA_le_max : tierLe A pMax = A :=
        h_le_max A ((Finset.image_subset_image Finset.subset_union_left).trans hP)
      have hB_le_max : tierLe B pMax = B :=
        h_le_max B ((Finset.image_subset_image Finset.subset_union_right).trans hP)
      have h_split : ∀ Z : Finset Job, tierLe Z pMax = Z →
          work Z = work (tierLt Z pMax) + (tierEq Z pMax).card * pMax ∧
          Z.card = (tierLt Z pMax).card + (tierEq Z pMax).card := by
        intro Z hZ
        have hu : tierLt Z pMax ∪ tierEq Z pMax = Z := (tierLt_union_tierEq Z pMax).trans hZ
        refine ⟨?_, ?_⟩
        · conv_lhs => rw [← hu, work_union_of_disjoint (disjoint_tierLt_tierEq Z pMax)]
          congr 1
          rw [work_def, Finset.sum_congr rfl fun γ hγ ↦ (mem_tierEq_iff.mp hγ).2,
            Finset.sum_const, nsmul_eq_mul]
        · conv_lhs => rw [← hu]
          exact Finset.card_union_of_disjoint (disjoint_tierLt_tierEq Z pMax)
      obtain ⟨hA_split, hA_card_split⟩ := h_split A hA_le_max
      obtain ⟨hB_split, hB_card_split⟩ := h_split B hB_le_max
      let P' := P.erase pMax
      have hP'_ssub : P' ⊂ P := Finset.erase_ssubset hpMax_mem
      by_cases hP'ne : P'.Nonempty
      · let p₂ := P'.max' hP'ne
        have hp₂_mem : p₂ ∈ P' := Finset.max'_mem P' hP'ne
        have hp₂_lt : p₂ < pMax :=
          lt_of_le_of_ne (Finset.le_max' P p₂ (Finset.mem_of_mem_erase hp₂_mem))
            (Finset.ne_of_mem_erase hp₂_mem)
        have hlt_eq_p₂ : ∀ Z : Finset Job, Z.image Job.p ⊆ P →
            tierLt Z pMax = tierLe Z p₂ := by
          intro Z hZP
          ext γ
          simp only [mem_tierLt_iff, mem_tierLe_iff]
          refine ⟨fun ⟨hγZ, hlt⟩ ↦ ⟨hγZ, Finset.le_max' P' γ.p
            (Finset.mem_erase.mpr ⟨hlt.ne, hZP (Finset.mem_image_of_mem _ hγZ)⟩)⟩,
            fun ⟨hγZ, hle₂⟩ ↦ ⟨hγZ, hle₂.trans_lt hp₂_lt⟩⟩
        have hlt_le : (tierLt B pMax).card ≤ (tierLt A pMax).card := by
          rw [hlt_eq_p₂ A ((Finset.image_subset_image Finset.subset_union_left).trans hP),
            hlt_eq_p₂ B ((Finset.image_subset_image Finset.subset_union_right).trans hP)]
          exact hle p₂ (Finset.mem_of_mem_erase hp₂_mem)
        let l := Scheduling.eddSort Job.p (tierLt A pMax).toList
        have hl_perm : l.Perm (tierLt A pMax).toList :=
          Scheduling.eddSort_perm Job.p (tierLt A pMax).toList
        have hl_nodup : l.Nodup := (Finset.nodup_toList _).perm hl_perm.symm
        have hl_toFinset : l.toFinset = tierLt A pMax := by
          ext γ
          rw [List.mem_toFinset, hl_perm.mem_iff, Finset.mem_toList]
        have hl_len : l.length = (tierLt A pMax).card := by
          rw [← List.toFinset_card_of_nodup hl_nodup, hl_toFinset]
        let m := (tierLt B pMax).card
        have hm_le : m ≤ l.length := hl_len.symm ▸ hlt_le
        let A' := (l.take m).toFinset
        have hA'_sub : A' ⊆ tierLt A pMax := by
          intro γ hγ
          rw [← hl_toFinset, List.mem_toFinset]
          exact List.mem_of_mem_take (List.mem_toFinset.mp hγ)
        have hA'_card : A'.card = (tierLt B pMax).card := by
          have htake_nodup : (l.take m).Nodup := hl_nodup.sublist (List.take_sublist m l)
          rw [List.toFinset_card_of_nodup htake_nodup, List.length_take, min_eq_left hm_le]
        have hP'_sub : (A' ∪ tierLt B pMax).image Job.p ⊆ P' := by
          intro q hq
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hq
          rcases Finset.mem_union.mp hγ with h1 | h2
          · exact Finset.mem_erase.mpr ⟨(mem_tierLt_iff.mp (hA'_sub h1)).2.ne,
              hP (Finset.mem_image_of_mem _
                (Finset.mem_union_left _ (tierLt_subset A pMax (hA'_sub h1))))⟩
          · exact Finset.mem_erase.mpr ⟨(mem_tierLt_iff.mp h2).2.ne,
              hP (Finset.mem_image_of_mem _
                (Finset.mem_union_right _ (tierLt_subset B pMax h2)))⟩
        have hle' : ∀ p ∈ P', (tierLe (tierLt B pMax) p).card ≤ (tierLe A' p).card := by
          intro p hpP'
          rw [card_tierLe_take_eddSort hl_nodup
              (by rw [isSJF_def]; exact Scheduling.isEDD_eddSort Job.p _) hm_le p, hl_toFinset]
          refine le_min (Finset.card_le_card (tierLe_subset (tierLt B pMax) p)) ?_
          have hsub_B : tierLe (tierLt B pMax) p ⊆ tierLe B p := fun γ hγ ↦
            mem_tierLe_iff.mpr ⟨tierLt_subset B pMax (mem_tierLe_iff.mp hγ).1,
              (mem_tierLe_iff.mp hγ).2⟩
          have hsub_A : tierLe A p ⊆ tierLe (tierLt A pMax) p := by
            intro γ hγ
            obtain ⟨hγA, hγp⟩ := mem_tierLe_iff.mp hγ
            have hp_lt : p < pMax :=
              lt_of_le_of_ne (Finset.le_max' P p (Finset.mem_of_mem_erase hpP'))
                (Finset.ne_of_mem_erase hpP')
            exact mem_tierLe_iff.mpr ⟨mem_tierLt_iff.mpr ⟨hγA, hγp.trans_lt hp_lt⟩, hγp⟩
          exact (Finset.card_le_card hsub_B).trans
            ((hle p (Finset.mem_of_mem_erase hpP')).trans (Finset.card_le_card hsub_A))
        have hwork_ih : work A' ≤ work (tierLt B pMax) :=
          ih P' hP'_ssub hP'_sub hA'_card hle'
        have hwork_diff : work (tierLt A pMax \ A') ≤
            ((tierLt A pMax).card - (tierLt B pMax).card : ℝ) * pMax := by
          rw [work_def]
          have hsum_le : ∑ γ ∈ tierLt A pMax \ A', γ.p ≤
              ∑ _ ∈ tierLt A pMax \ A', pMax :=
            Finset.sum_le_sum fun γ hγ ↦
              (mem_tierLt_iff.mp (Finset.mem_sdiff.mp hγ).1).2.le
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA'_sub,
            hA'_card, Nat.cast_sub hlt_le] at hsum_le
          exact hsum_le
        have hcard_rel :
            ((tierLt A pMax).card - (tierLt B pMax).card : ℝ) + (tierEq A pMax).card =
              (tierEq B pMax).card := by
          exact_mod_cast (by omega :
            ((tierLt A pMax).card - (tierLt B pMax).card) + (tierEq A pMax).card =
              (tierEq B pMax).card)
        have hmul :
            ((tierLt A pMax).card - (tierLt B pMax).card : ℝ) * pMax +
              (tierEq A pMax).card * pMax = (tierEq B pMax).card * pMax := by
          linear_combination pMax * hcard_rel
        rw [hA_split, hB_split, ← work_sdiff_add hA'_sub]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hP'ne
        have h_lt_empty : ∀ Z : Finset Job, Z.image Job.p ⊆ P → tierLt Z pMax = ∅ := by
          intro Z hZP
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ
          obtain ⟨hγZ, hlt⟩ := mem_tierLt_iff.mp hγ
          have hmemP' : γ.p ∈ P' :=
            Finset.mem_erase.mpr ⟨hlt.ne, hZP (Finset.mem_image_of_mem _ hγZ)⟩
          rw [hP'ne] at hmemP'
          exact Finset.notMem_empty _ hmemP'
        have hAlt_empty := h_lt_empty A
          ((Finset.image_subset_image Finset.subset_union_left).trans hP)
        have hBlt_empty := h_lt_empty B
          ((Finset.image_subset_image Finset.subset_union_right).trans hP)
        rw [hA_split, hB_split, hAlt_empty, hBlt_empty, work_empty, zero_add, zero_add]
        rw [hAlt_empty, Finset.card_empty, zero_add] at hA_card_split
        rw [hBlt_empty, Finset.card_empty, zero_add] at hB_card_split
        rw [← hA_card_split, ← hB_card_split, hcard]
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      subst hPne
      have hAB : A ∪ B = ∅ := by
        by_contra hne
        obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact Finset.notMem_empty _ (hP (Finset.mem_image_of_mem _ hγ))
      rw [Finset.union_eq_empty] at hAB; rw [hAB.1, hAB.2, work_empty]

/-- **Lexicographic characterization** (`main.tex:799`): `greedySets S = lexSubsets S`. -/
theorem greedySets_eq_lexSubsets {S : Finset Job} (hS : IsJobSet S) :
    greedySets S = lexSubsets S := by
  ext X
  constructor
  · intro hX
    rw [mem_lexSubsets_iff]
    refine ⟨mem_feasibleSubsets_of_mem_greedySets hX, fun Y hY p _ ↦ ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_greedySets_iff.mp hX
    obtain ⟨hsched, hSJF⟩ := mem_sjfSet_iff.mp hσ
    let σ₁ := σ.filter (fun α ↦ α.p ≤ p)
    have hσ₁_sjf : σ₁ ∈ sjfSet (tierLe S p) := by
      rw [mem_sjfSet_iff, isSchedule_iff]
      refine ⟨⟨hsched.nodup.filter _, fun α ↦ ?_⟩, hSJF.sublist List.filter_sublist⟩
      rw [List.mem_filter, hsched.mem_iff, mem_tierLe_iff]
      simp
    have htier_greedy : tierLe (greedySeq σ) p ∈ greedySets (tierLe S p) :=
      mem_greedySets_iff.mpr ⟨σ₁, hσ₁_sjf, tierLe_greedySeq_of_isSJF hSJF p⟩
    rw [card_eq_rank_of_mem_greedySets (hS.subset (tierLe_subset S p)) htier_greedy]
    obtain ⟨hYS, hYfeas⟩ := mem_feasibleSubsets_iff.mp hY
    refine card_le_rank
      (mem_feasibleSubsets_iff.mpr ⟨fun α hα ↦ ?_, hYfeas.subset (tierLe_subset Y p)⟩)
    obtain ⟨hαY, hαp⟩ := mem_tierLe_iff.mp hα
    exact mem_tierLe_iff.mpr ⟨hYS hαY, hαp⟩
  · intro hX
    obtain ⟨hXfeas, hXmax⟩ := mem_lexSubsets_iff.mp hX
    have hX_big : X ∈ bigSubsets S := by
      rw [mem_bigSubsets_iff]
      refine ⟨hXfeas, ?_⟩
      obtain ⟨B, hB⟩ := bigSubsets_nonempty S
      obtain ⟨hBfeas, hBcard⟩ := mem_bigSubsets_iff.mp hB
      let P : Finset ℝ := (X ∪ B).image Job.p
      by_cases hPne : P.Nonempty
      · let pMax := P.max' hPne
        have hpMax_pos : 0 < pMax := by
          obtain ⟨q, hq⟩ := hPne
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hq
          exact γ.hp.trans_le (Finset.le_max' P γ.p hq)
        have hX_eq : tierLe X pMax = X := by
          ext γ
          simp only [mem_tierLe_iff, and_iff_left_iff_imp]
          intro hγ
          exact Finset.le_max' P γ.p (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hγ))
        have hB_eq : tierLe B pMax = B := by
          ext γ
          simp only [mem_tierLe_iff, and_iff_left_iff_imp]
          intro hγ
          exact Finset.le_max' P γ.p (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hγ))
        have hle := hXmax B hBfeas pMax hpMax_pos
        rw [hX_eq, hB_eq, hBcard] at hle
        exact le_antisymm (card_le_rank hXfeas) hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hPne
        have h_empty : ∀ Z : Finset Job, Z ⊆ X ∪ B → Z = ∅ := by
          intro Z hZ
          by_contra hne
          obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact Finset.notMem_empty γ.p (hPne ▸ Finset.mem_image_of_mem _ (hZ hγ))
        rw [h_empty X Finset.subset_union_left, ← h_empty B Finset.subset_union_right, hBcard]
    have hX_short : X ∈ shortSubsets S := by
      rw [mem_shortSubsets_iff]
      refine ⟨hX_big, fun Y hY ↦ ?_⟩
      obtain ⟨hYfeas, hYcard⟩ := mem_bigSubsets_iff.mp hY
      have hXcard := (mem_bigSubsets_iff.mp hX_big).2
      refine work_le_of_tierLe_card_le Finset.Subset.rfl (hXcard.trans hYcard.symm) ?_
      intro p hpP
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hpP
      exact hXmax Y hYfeas γ.p γ.hp
    rw [shortSubsets_eq_shortSubsetsOfCard,
      ← prefix_eq_shortSubsetsOfCard hS le_rfl,
      greedyPrefixSets_rank_eq_greedySets hS] at hX_short
    exact hX_short

/-! ### 4. Section 4.1: Tier Orthogonality (`\label{sec:orthog}`, Lemma 4.3) -/

/-- Tier-`p` bases
`\mathcal{B}_{S,p} = \{(\mathrm{greedy}(\sigma))^{=p} \mid \sigma \in \mathrm{sjf}(S)\}`
(`main.tex:815–819`). -/
noncomputable def tierBases (S : Finset Job) (p : ℝ) : Set (Finset Job) :=
  {B | ∃ σ ∈ sjfSet S, B = tierEq (greedySeq σ) p}

@[simp, grind =] theorem mem_tierBases_iff {S B : Finset Job} {p : ℝ} :
    B ∈ tierBases S p ↔ ∃ σ ∈ sjfSet S, B = tierEq (greedySeq σ) p := by rfl

/-- Acceptance characterization for appending a single job `α` with `∀ β ∈ R, β.p ≤ α.p` after
any SJF schedule `σ` of `R` (`main.tex:832–839`). -/
theorem mem_greedySeq_append_singleton_iff {R : Finset Job} {σ : List Job} {α : Job}
    (hR : IsJobSet R) (hp : ∀ β ∈ R, β.p ≤ α.p) (hnodup : (σ ++ [α]).Nodup)
    (hσ : σ ∈ sjfSet R) :
    α ∈ greedySeq (σ ++ [α]) ↔ rank (insert α R) = rank R + 1 := by
  obtain ⟨hsched, hSJF⟩ := mem_sjfSet_iff.mp hσ
  have hα_not_σ : α ∉ σ := by
    rw [List.nodup_append] at hnodup
    exact fun h ↦ hnodup.2.2 α h α List.mem_cons_self rfl
  have hα_not_R : α ∉ R := fun h ↦ hα_not_σ ((hsched.mem_iff α).mpr h)
  set X := greedySeq σ
  have hX_greedy : X ∈ greedySets R := mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩
  have hX_card : X.card = rank R := card_eq_rank_of_mem_greedySets hR hX_greedy
  have hX_sub : X ⊆ R := subset_of_mem_greedySets hX_greedy
  have hα_not_X : α ∉ X := fun h ↦ hα_not_R (hX_sub h)
  rw [mem_greedySeq_iff_of_split hnodup]
  constructor
  · intro hfeas_ins
    have hle1 : rank R + 1 ≤ rank (insert α R) := by
      have hins_mem : insert α X ∈ feasibleSubsets (insert α R) :=
        mem_feasibleSubsets_iff.mpr ⟨Finset.insert_subset_insert α hX_sub, hfeas_ins⟩
      have hcard_ins : (insert α X).card = rank R + 1 := by
        rw [Finset.card_insert_of_notMem hα_not_X, hX_card]
      exact hcard_ins ▸ card_le_rank hins_mem
    have hle2 : rank (insert α R) ≤ rank R + 1 := by
      obtain ⟨Z, hZ, hZcard⟩ := exists_feasible_card_eq_rank (insert α R)
      obtain ⟨hZsub, hZfeas⟩ := mem_feasibleSubsets_iff.mp hZ
      have hZ_erase_sub : Z.erase α ⊆ R := fun β hβ ↦
        (Finset.mem_insert.mp (hZsub (Finset.mem_of_mem_erase hβ))).resolve_left
          (Finset.ne_of_mem_erase hβ)
      have hcard_erase := card_le_rank
        (mem_feasibleSubsets_iff.mpr ⟨hZ_erase_sub, hZfeas.subset (Finset.erase_subset α Z)⟩)
      have hcard_le : Z.card ≤ (Z.erase α).card + 1 := by
        by_cases hαZ : α ∈ Z
        · rw [Finset.card_erase_of_mem hαZ]
          have hpos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨α, hαZ⟩
          omega
        · rw [Finset.erase_eq_of_notMem hαZ]
          omega
      omega
    exact le_antisymm hle2 hle1
  · intro hrank_eq
    by_contra hnot_feas
    have hgreedy_eq : greedySeq (σ ++ [α]) = X := by
      rw [greedySeq_append, greedySeqAux_cons,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_feas, greedySeqAux_nil]
    have hσ'_sjf : σ ++ [α] ∈ sjfSet (insert α R) := by
      rw [mem_sjfSet_iff, isSchedule_iff]
      refine ⟨⟨hnodup, fun β ↦ by simp [hsched.mem_iff, or_comm]⟩, ?_⟩
      rw [isSJF_iff, List.pairwise_append]
      refine ⟨isSJF_iff.mp hSJF, List.pairwise_singleton _ α, fun β hβ γ hγ ↦ ?_⟩
      rw [List.mem_singleton.mp hγ]
      exact hp β ((hsched.mem_iff β).mp hβ)
    obtain ⟨Y₀, hY₀⟩ := shortSubsetsOfCard_nonempty (S := insert α R) (i := rank R + 1)
      (le_of_eq hrank_eq.symm)
    have hcard_le : (greedySeq (σ ++ [α])).card ≤ rank R + 1 := by
      rw [hgreedy_eq, hX_card]
      omega
    obtain ⟨Y', hY', hsub', _⟩ :=
      exists_short_superset_sameProcDist hσ'_sjf (List.prefix_refl _) hcard_le rfl hY₀
    obtain ⟨hY'mem, hY'card, _⟩ := mem_shortSubsetsOfCard_iff.mp hY'
    obtain ⟨hY'sub, hY'feas⟩ := mem_feasibleSubsets_iff.mp hY'mem
    have hα_in_Y' : α ∈ Y' := by
      by_contra hα_not_Y'
      have hY'_sub_R : Y' ⊆ R := fun β hβ ↦
        (Finset.mem_insert.mp (hY'sub hβ)).resolve_left (fun h ↦ hα_not_Y' (h ▸ hβ))
      have hle := card_le_rank (mem_feasibleSubsets_iff.mpr ⟨hY'_sub_R, hY'feas⟩)
      omega
    rw [hgreedy_eq] at hsub'
    exact hnot_feas (hY'feas.subset (Finset.insert_subset hα_in_Y' hsub'))

private lemma sjf_eq_filter_lt_append_eq_append_gt (p : ℝ) :
    ∀ {σ : List Job}, IsSJF σ →
      σ = σ.filter (fun α ↦ α.p < p) ++
            (σ.filter (fun α ↦ α.p = p) ++ σ.filter (fun α ↦ p < α.p))
  | [], _ => rfl
  | a :: as, hSJF => by
    rw [isSJF_iff, List.pairwise_cons] at hSJF
    rcases lt_trichotomy a.p p with hlt | heq | hgt
    · rw [List.filter_cons_of_pos (by simpa using hlt),
        List.filter_cons_of_neg (by simpa using hlt.ne),
        List.filter_cons_of_neg (by simpa using not_lt.mpr hlt.le), List.cons_append]
      congr 1
      exact sjf_eq_filter_lt_append_eq_append_gt p (isSJF_iff.mpr hSJF.2)
    · have hnone_lt : as.filter (fun b ↦ b.p < p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact not_lt.mpr (heq ▸ hSJF.1 b hb) (of_decide_eq_true hbp)
      rw [List.filter_cons_of_neg (by simp [heq]), hnone_lt,
        List.filter_cons_of_pos (by simp [heq]),
        List.filter_cons_of_neg (by simp [heq]), List.nil_append, List.cons_append]
      congr 1
      have ih := sjf_eq_filter_lt_append_eq_append_gt p (isSJF_iff.mpr hSJF.2)
      rw [hnone_lt, List.nil_append] at ih
      exact ih
    · have hnone_lt : as.filter (fun b ↦ b.p < p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact not_lt.mpr (hgt.le.trans (hSJF.1 b hb)) (of_decide_eq_true hbp)
      have hnone_eq : as.filter (fun b ↦ b.p = p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact (hgt.trans_le (hSJF.1 b hb)).ne' (of_decide_eq_true hbp)
      have hall_gt : as.filter (fun b ↦ p < b.p) = as := by
        rw [List.filter_eq_self]
        intro b hb
        simp only [decide_eq_true_eq]
        exact hgt.trans_le (hSJF.1 b hb)
      rw [List.filter_cons_of_neg (by simpa using not_lt.mpr hgt.le), hnone_lt,
        List.filter_cons_of_neg (by simpa using hgt.ne'), hnone_eq,
        List.filter_cons_of_pos (by simpa using hgt), hall_gt, List.nil_append, List.nil_append]

private lemma tierEq_greedySeqAux_of_all_gt {X : Finset Job} {σ : List Job} {p : ℝ}
    (hgt : ∀ β ∈ σ, p < β.p) :
    tierEq (greedySeqAux X σ) p = tierEq X p := by
  ext α
  simp only [mem_tierEq_iff]
  constructor
  · rintro ⟨hα, rfl⟩
    rcases Finset.mem_union.mp (greedySeqAux_subset_union X σ hα) with hX | hσ
    · exact ⟨hX, rfl⟩
    · exact absurd (hgt α (List.mem_toFinset.mp hσ)) (lt_irrefl _)
  · rintro ⟨hX, rfl⟩
    exact ⟨subset_greedySeqAux X σ hX, rfl⟩

private lemma flatten_map_tier_nodup_and_mem {S : Finset Job} (τ : ℝ → List Job)
    (hτ : ∀ p : ℝ, (τ p).Nodup ∧ ∀ α, α ∈ τ p ↔ α ∈ tierEq S p) :
    ∀ {ps : List ℝ}, ps.Nodup →
      (ps.map τ).flatten.Nodup ∧
        ∀ α, α ∈ (ps.map τ).flatten ↔ ∃ p ∈ ps, α ∈ tierEq S p
  | [], _ => by simp
  | p :: ps, hps => by
    rw [List.nodup_cons] at hps
    obtain ⟨hih_nodup, hih_mem⟩ := flatten_map_tier_nodup_and_mem τ hτ hps.2
    simp only [List.map_cons, List.flatten_cons]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(hτ p).1, hih_nodup, fun α hα1 β hβ2 hαβ ↦ ?_⟩
      subst hαβ
      have hp1 : α.p = p := (mem_tierEq_iff.mp ((hτ p).2 α |>.mp hα1)).2
      obtain ⟨q, hq, hα2⟩ := (hih_mem α).mp hβ2
      have hq2 : α.p = q := (mem_tierEq_iff.mp hα2).2
      exact hps.1 ((hp1.symm.trans hq2) ▸ hq)
    · intro α
      rw [List.mem_append, (hτ p).2 α, hih_mem α]
      simp

private lemma flatten_map_tier_isSJF {S : Finset Job} (τ : ℝ → List Job)
    (hτ : ∀ p : ℝ, ∀ α ∈ τ p, α ∈ tierEq S p) :
    ∀ {ps : List ℝ}, ps.Pairwise (· < ·) → IsSJF (ps.map τ).flatten
  | [], _ => by simp [isSJF_iff]
  | p :: ps, hps => by
    rw [List.pairwise_cons] at hps
    simp only [List.map_cons, List.flatten_cons, isSJF_iff, List.pairwise_append]
    refine ⟨?_, isSJF_iff.mp (flatten_map_tier_isSJF τ hτ hps.2), fun a ha b hb ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      rw [(mem_tierEq_iff.mp (hτ p _ (List.getElem_mem hi))).2,
        (mem_tierEq_iff.mp (hτ p _ (List.getElem_mem hj))).2]
    · have ha_eq : a.p = p := (mem_tierEq_iff.mp (hτ p a ha)).2
      rw [List.mem_flatten] at hb
      obtain ⟨l, hl, hbl⟩ := hb
      rw [List.mem_map] at hl
      obtain ⟨q, hq, rfl⟩ := hl
      have hb_eq : b.p = q := (mem_tierEq_iff.mp (hτ q b hbl)).2
      rw [ha_eq, hb_eq]
      exact (hps.1 q hq).le

/-- **Lemma 4.3**: a subset `X` of a job-set `S` belongs to
`greedySets S` if and only if `tierEq X p ∈ tierBases S p` for every positive real `p`. -/
theorem tierOrthog {S : Finset Job} (hS : IsJobSet S) :
    greedySets S = {X | X ⊆ S ∧ ∀ p : ℝ, 0 < p → tierEq X p ∈ tierBases S p} := by
  classical
  ext X
  change X ∈ greedySets S ↔ X ⊆ S ∧ ∀ p : ℝ, 0 < p → tierEq X p ∈ tierBases S p
  constructor
  · intro hX
    refine ⟨subset_of_mem_greedySets hX, fun p _ ↦ ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_greedySets_iff.mp hX
    exact mem_tierBases_iff.mpr ⟨σ, hσ, rfl⟩
  · rintro ⟨hXS, hB⟩
    let σOf : ℝ → List Job := fun p ↦
      if hp : 0 < p then Classical.choose (hB p hp) else []
    have hσOf_spec : ∀ p : ℝ, 0 < p →
        σOf p ∈ sjfSet S ∧ tierEq X p = tierEq (greedySeq (σOf p)) p := by
      intro p hp
      simp only [σOf, hp, ↓reduceDIte]
      exact Classical.choose_spec (hB p hp)
    let τ : ℝ → List Job := fun p ↦ (σOf p).filter (fun α ↦ α.p = p)
    have hτ_prop : ∀ p : ℝ, (τ p).Nodup ∧ ∀ α, α ∈ τ p ↔ α ∈ tierEq S p := by
      intro p
      by_cases hp : 0 < p
      · obtain ⟨hσp, _⟩ := hσOf_spec p hp
        have hsched := (mem_sjfSet_iff.mp hσp).1
        refine ⟨hsched.nodup.filter _, fun α ↦ ?_⟩
        simp only [τ, List.mem_filter, decide_eq_true_eq, mem_tierEq_iff, hsched.mem_iff]
      · simp only [τ, σOf, hp, ↓reduceDIte, List.filter_nil, List.nodup_nil,
          List.not_mem_nil, false_iff, true_and]
        intro α hα
        exact hp ((mem_tierEq_iff.mp hα).2 ▸ α.hp)
    let P : Finset ℝ := S.image Job.p
    let ps : List ℝ := P.sort (· ≤ ·)
    have hps_nodup : ps.Nodup := Finset.sort_nodup P (· ≤ ·)
    have hps_sorted : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort P (· ≤ ·)
    have hps_lt : ps.Pairwise (· < ·) :=
      (hps_sorted.and hps_nodup).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
    have hps_mem : ∀ p, p ∈ ps ↔ p ∈ P := fun _ ↦ Finset.mem_sort (· ≤ ·)
    let σ : List Job := (ps.map τ).flatten
    obtain ⟨hσ_nodup, hσ_mem⟩ := flatten_map_tier_nodup_and_mem τ hτ_prop hps_nodup
    have hσ_sjf : σ ∈ sjfSet S := by
      rw [mem_sjfSet_iff, isSchedule_iff]
      refine ⟨⟨hσ_nodup, fun α ↦ ?_⟩,
        flatten_map_tier_isSJF τ (fun p α hα ↦ (hτ_prop p).2 α |>.mp hα) hps_lt⟩
      rw [hσ_mem]
      exact ⟨fun ⟨_, _, hαp⟩ ↦ (mem_tierEq_iff.mp hαp).1,
        fun hαS ↦ ⟨α.p, (hps_mem α.p).mpr (Finset.mem_image_of_mem _ hαS),
          mem_tierEq_iff.mpr ⟨hαS, rfl⟩⟩⟩
    have htier_eq_all : ∀ p : ℝ, tierEq (greedySeq σ) p = tierEq X p := by
      intro p
      by_cases hp_ps : p ∈ ps
      · have hp_pos : 0 < p := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp ((hps_mem p).mp hp_ps)
          exact γ.hp
        obtain ⟨ps₁, ps₂, hps_split⟩ := List.append_of_mem hp_ps
        have hps_lt' : (ps₁ ++ p :: ps₂).Pairwise (· < ·) := hps_split ▸ hps_lt
        rw [List.pairwise_append, List.pairwise_cons] at hps_lt'
        let σ_lt := (ps₁.map τ).flatten
        let σ_gt := (ps₂.map τ).flatten
        have hσ_eq : σ = (σ_lt ++ τ p) ++ σ_gt := by
          simp [σ, σ_lt, σ_gt, hps_split, List.append_assoc]
        have hσ_lt_sjf : σ_lt ∈ sjfSet (tierLt S p) := by
          have h1 : (ps₁ ++ p :: ps₂).Nodup := hps_split ▸ hps_nodup
          obtain ⟨hnodup_lt, hmem_lt'⟩ :=
            flatten_map_tier_nodup_and_mem τ hτ_prop (List.nodup_append.mp h1).1
          rw [mem_sjfSet_iff, isSchedule_iff]
          refine ⟨⟨hnodup_lt, fun α ↦ ?_⟩,
            flatten_map_tier_isSJF τ (fun q α hα ↦ (hτ_prop q).2 α |>.mp hα) hps_lt'.1⟩
          rw [hmem_lt', mem_tierLt_iff]
          constructor
          · rintro ⟨q, hq, hαq⟩
            obtain ⟨hαS, hαq_eq⟩ := mem_tierEq_iff.mp hαq
            exact ⟨hαS, hαq_eq ▸ hps_lt'.2.2 q hq p List.mem_cons_self⟩
          · rintro ⟨hαS, hlt⟩
            have hαp_ps : α.p ∈ ps₁ ++ p :: ps₂ :=
              hps_split ▸ (hps_mem α.p).mpr (Finset.mem_image_of_mem _ hαS)
            rw [List.mem_append, List.mem_cons] at hαp_ps
            rcases hαp_ps with h1' | rfl | h2'
            · exact ⟨α.p, h1', mem_tierEq_iff.mpr ⟨hαS, rfl⟩⟩
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (hps_lt'.2.1.1 α.p h2') (not_lt.mpr hlt.le)
        have hσ_gt_prop : ∀ β ∈ σ_gt, p < β.p := by
          intro β hβ
          rw [List.mem_flatten] at hβ
          obtain ⟨l, hl, hβl⟩ := hβ
          rw [List.mem_map] at hl
          obtain ⟨q, hq, rfl⟩ := hl
          rw [(mem_tierEq_iff.mp ((hτ_prop q).2 β |>.mp hβl)).2]
          exact hps_lt'.2.1.1 q hq
        obtain ⟨hσp_sjf, hX_tier_p⟩ := hσOf_spec p hp_pos
        obtain ⟨hσp_sched, hσp_SJF⟩ := mem_sjfSet_iff.mp hσp_sjf
        let σp_lt := (σOf p).filter (fun α ↦ α.p < p)
        let σp_gt := (σOf p).filter (fun α ↦ p < α.p)
        have hσp_split : σOf p = (σp_lt ++ τ p) ++ σp_gt := by
          have hs := sjf_eq_filter_lt_append_eq_append_gt p hσp_SJF
          simpa [σp_lt, τ, σp_gt, List.append_assoc] using hs
        have hσp_lt_sjf : σp_lt ∈ sjfSet (tierLt S p) := by
          rw [mem_sjfSet_iff, isSchedule_iff]
          refine ⟨⟨hσp_sched.nodup.filter _, fun α ↦ ?_⟩, hσp_SJF.sublist List.filter_sublist⟩
          simp only [σp_lt, List.mem_filter, decide_eq_true_eq, mem_tierLt_iff, hσp_sched.mem_iff]
        have hσp_gt_prop : ∀ β ∈ σp_gt, p < β.p := by
          intro β hβ
          simp only [σp_gt, List.mem_filter, decide_eq_true_eq] at hβ
          exact hβ.2
        have htier_mid :
            tierEq (greedySeq (σ_lt ++ τ p)) p = tierEq (greedySeq (σp_lt ++ τ p)) p := by
          ext α
          simp only [mem_tierEq_iff]
          refine and_congr_left fun hαp ↦ ?_
          by_cases hατ : α ∈ τ p
          · obtain ⟨μ₁, μ₂, hτ_split⟩ := List.append_of_mem hατ
            let R₁ := tierLt S p ∪ μ₁.toFinset
            have hR₁_sub : R₁ ⊆ S :=
              Finset.union_subset (tierLt_subset S p) (fun β hβ ↦ by
                have hβτ : β ∈ τ p := hτ_split ▸ List.mem_append_left _ (List.mem_toFinset.mp hβ)
                exact (mem_tierEq_iff.mp ((hτ_prop p).2 β |>.mp hβτ)).1)
            have hR₁_hp : ∀ β ∈ R₁, β.p ≤ α.p := by
              intro β hβ
              rcases Finset.mem_union.mp hβ with h1 | h2
              · exact (mem_tierLt_iff.mp h1).2.le.trans hαp.symm.le
              · have hβτ : β ∈ τ p := hτ_split ▸ List.mem_append_left _ (List.mem_toFinset.mp h2)
                exact ((mem_tierEq_iff.mp ((hτ_prop p).2 β |>.mp hβτ)).2.trans hαp.symm).le
            have hnodup_μ : (μ₁ ++ α :: μ₂).Nodup := hτ_split ▸ (hτ_prop p).1
            have hnodup_μ₁ : μ₁.Nodup := (List.nodup_append.mp hnodup_μ).1
            have hα_not_μ₁ : α ∉ μ₁ := fun h ↦
              (List.nodup_append.mp hnodup_μ).2.2 α h α List.mem_cons_self rfl
            have hdisj_lt_μ₁ : Disjoint (tierLt S p) μ₁.toFinset := by
              rw [Finset.disjoint_left]
              intro β hβ1 hβ2
              have hβτ : β ∈ τ p := hτ_split ▸ List.mem_append_left _ (List.mem_toFinset.mp hβ2)
              exact (mem_tierLt_iff.mp hβ1).2.ne
                (mem_tierEq_iff.mp ((hτ_prop p).2 β |>.mp hβτ)).2
            have hmk_sjf : ∀ {l : List Job}, l ∈ sjfSet (tierLt S p) →
                l ++ μ₁ ∈ sjfSet R₁ ∧ ((l ++ μ₁) ++ [α]).Nodup := by
              intro l hl
              obtain ⟨hl_sched, hl_SJF⟩ := mem_sjfSet_iff.mp hl
              have hnodup_lμ : (l ++ μ₁).Nodup := by
                rw [List.nodup_append]
                refine ⟨hl_sched.nodup, hnodup_μ₁, fun x hx y hy hxy ↦ ?_⟩
                subst hxy
                exact Finset.disjoint_left.mp hdisj_lt_μ₁
                  ((hl_sched.mem_iff x).mp hx) (List.mem_toFinset.mpr hy)
              have hsched_lμ : IsSchedule R₁ (l ++ μ₁) := by
                rw [isSchedule_iff]
                refine ⟨hnodup_lμ, fun β ↦ ?_⟩
                rw [List.mem_append, hl_sched.mem_iff, ← List.mem_toFinset]
                exact Finset.mem_union.symm
              have hSJF_lμ : IsSJF (l ++ μ₁) := by
                rw [isSJF_iff, List.pairwise_append]
                refine ⟨isSJF_iff.mp hl_SJF, ?_, fun x hx y hy ↦ ?_⟩
                · rw [List.pairwise_iff_getElem]
                  intro i j hi hj _
                  have hi' : μ₁[i] ∈ τ p := hτ_split ▸ List.mem_append_left _ (List.getElem_mem hi)
                  have hj' : μ₁[j] ∈ τ p := hτ_split ▸ List.mem_append_left _ (List.getElem_mem hj)
                  rw [(mem_tierEq_iff.mp ((hτ_prop p).2 _ |>.mp hi')).2,
                    (mem_tierEq_iff.mp ((hτ_prop p).2 _ |>.mp hj')).2]
                · have hy' : y ∈ τ p := hτ_split ▸ List.mem_append_left _ hy
                  have hxeq := (mem_tierLt_iff.mp ((hl_sched.mem_iff x).mp hx)).2
                  have hyeq := (mem_tierEq_iff.mp ((hτ_prop p).2 y |>.mp hy')).2
                  exact (hyeq ▸ hxeq).le
              have hnodup_lμα : ((l ++ μ₁) ++ [α]).Nodup := by
                rw [List.nodup_append]
                refine ⟨hnodup_lμ, List.nodup_singleton α, fun x hx y hy hxy ↦ ?_⟩
                have hxα : x = α := hxy.trans (List.mem_singleton.mp hy)
                subst hxα
                rcases List.mem_append.mp hx with hxl | hxμ₁
                · exact (mem_tierLt_iff.mp ((hl_sched.mem_iff x).mp hxl)).2.ne hαp
                · exact hα_not_μ₁ hxμ₁
              exact ⟨mem_sjfSet_iff.mpr ⟨hsched_lμ, hSJF_lμ⟩, hnodup_lμα⟩
            obtain ⟨h1_sjf, h1_nodup⟩ := hmk_sjf hσ_lt_sjf
            obtain ⟨h2_sjf, h2_nodup⟩ := hmk_sjf hσp_lt_sjf
            have hpref_iff : ∀ {l : List Job},
                α ∈ greedySeq (l ++ τ p) ↔ α ∈ greedySeq ((l ++ μ₁) ++ [α]) := by
              intro l
              have hpref : (l ++ μ₁) ++ [α] <+: l ++ τ p :=
                ⟨μ₂, by simp [hτ_split, List.append_assoc]⟩
              refine ⟨fun hmem ↦ ?_, fun hmem ↦ greedySeq_prefix_subset hpref hmem⟩
              obtain ⟨τ', hτ'⟩ := hpref
              have hmem' : α ∈ greedySeqAux (greedySeq ((l ++ μ₁) ++ [α])) τ' := by
                rw [← greedySeq_append, hτ']
                exact hmem
              rcases Finset.mem_union.mp (greedySeqAux_subset_union _ _ hmem') with h1 | h2
              · exact h1
              · exfalso
                have hτ'_eq : τ' = μ₂ := by simpa [hτ_split, List.append_assoc] using hτ'
                subst hτ'_eq
                exact (List.nodup_cons.mp (List.nodup_append.mp hnodup_μ).2.1).1
                  (List.mem_toFinset.mp h2)
            rw [hpref_iff, hpref_iff,
              mem_greedySeq_append_singleton_iff (hS.subset hR₁_sub) hR₁_hp h1_nodup h1_sjf,
              mem_greedySeq_append_singleton_iff (hS.subset hR₁_sub) hR₁_hp h2_nodup h2_sjf]
          · have hnot_mem : ∀ {l : List Job}, l ∈ sjfSet (tierLt S p) →
                α ∉ greedySeq (l ++ τ p) := by
              intro l hl hmem
              rcases List.mem_append.mp (List.mem_toFinset.mp (greedySeq_subset _ hmem)) with
                h1 | h2
              · exact (mem_tierLt_iff.mp (((mem_sjfSet_iff.mp hl).1.mem_iff α).mp h1)).2.ne hαp
              · exact hατ h2
            exact iff_of_false (hnot_mem hσ_lt_sjf) (hnot_mem hσp_lt_sjf)
        have hLHS : tierEq (greedySeq σ) p = tierEq (greedySeq (σ_lt ++ τ p)) p :=
          hσ_eq ▸ (greedySeq_append _ _ ▸ tierEq_greedySeqAux_of_all_gt hσ_gt_prop)
        have hRHS : tierEq (greedySeq (σOf p)) p = tierEq (greedySeq (σp_lt ++ τ p)) p :=
          hσp_split ▸ (greedySeq_append _ _ ▸ tierEq_greedySeqAux_of_all_gt hσp_gt_prop)
        calc tierEq (greedySeq σ) p = tierEq (greedySeq (σ_lt ++ τ p)) p := hLHS
          _ = tierEq (greedySeq (σp_lt ++ τ p)) p := htier_mid
          _ = tierEq (greedySeq (σOf p)) p := hRHS.symm
          _ = tierEq X p := hX_tier_p.symm
      · have hG_sub : greedySeq σ ⊆ S :=
          subset_of_mem_greedySets (mem_greedySets_iff.mpr ⟨σ, hσ_sjf, rfl⟩)
        have h_empty : ∀ Z : Finset Job, Z ⊆ S → tierEq Z p = ∅ := fun Z hZS' ↦
          Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
            obtain ⟨hαZ, hαp⟩ := mem_tierEq_iff.mp hα
            exact hp_ps ((hps_mem p).mpr (hαp ▸ Finset.mem_image_of_mem _ (hZS' hαZ)))
        rw [h_empty _ hG_sub, h_empty _ hXS]
    have hX_eq : greedySeq σ = X := by
      ext α; simpa [mem_tierEq_iff] using Finset.ext_iff.mp (htier_eq_all α.p) α
    exact mem_greedySets_iff.mpr ⟨σ, hσ_sjf, hX_eq.symm⟩

/-! ### 5. Three-Job Non-Matroid Counterexample -/

/-- **Non-matroid counterexample** (`main.tex:135, 225–227, 1483`): for `S = {α, β, γ}` with
`(id=1, d=1, p=1)`, `(id=2, d=2, p=1)`, `(id=3, d=2, p=2)`, both `{γ}` and `{α, β}` belong to
`feasibleSubsets S` with `|{γ}| < |{α, β}|`, yet neither `insert α {γ}` nor `insert β {γ}` is
feasible. -/
theorem feasibleSubsets_not_matroid :
    ∃ α β γ : Job,
      α.id = 1 ∧ α.d = 1 ∧ α.p = 1 ∧ β.id = 2 ∧ β.d = 2 ∧ β.p = 1 ∧
      γ.id = 3 ∧ γ.d = 2 ∧ γ.p = 2 ∧
      IsJobSet ({α, β, γ} : Finset Job) ∧
      ({γ} : Finset Job) ∈ feasibleSubsets ({α, β, γ} : Finset Job) ∧
      ({α, β} : Finset Job) ∈ feasibleSubsets ({α, β, γ} : Finset Job) ∧
      ({γ} : Finset Job).card < ({α, β} : Finset Job).card ∧
      ∀ x ∈ ({α, β} : Finset Job) \ {γ},
        insert x ({γ} : Finset Job) ∉ feasibleSubsets ({α, β, γ} : Finset Job) := by
  let α : Job := ⟨1, 1, 1, by norm_num, by norm_num⟩
  let β : Job := ⟨2, 2, 1, by norm_num, by norm_num⟩
  let γ : Job := ⟨3, 2, 2, by norm_num, by norm_num⟩
  have hαβ : α ≠ β := fun h ↦ by have := congrArg Job.id h; norm_num [α, β] at this
  have hαγ : α ≠ γ := fun h ↦ by have := congrArg Job.id h; norm_num [α, γ] at this
  have hβγ : β ≠ γ := fun h ↦ by have := congrArg Job.id h; norm_num [β, γ] at this
  refine ⟨α, β, γ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isJobSet_iff]; intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | rfl | (norm_num [α, β, γ] at huv)
  · rw [mem_feasibleSubsets_iff, isFeasible_iff]
    refine ⟨by simp, ⟨[γ], ?_⟩⟩
    rw [isFeasibleSchedule_iff, isSchedule_iff]
    exact ⟨⟨List.nodup_singleton γ, fun x ↦ by simp⟩, fun k ↦ by simp [γ]⟩
  · rw [mem_feasibleSubsets_iff, isFeasible_iff]
    refine ⟨by simp, ⟨[α, β], ?_⟩⟩
    rw [isFeasibleSchedule_iff, isSchedule_iff]
    refine ⟨⟨by simp [hαβ], fun x ↦ by simp [or_comm]⟩, fun k ↦ ?_⟩
    fin_cases k
    · simp [completionTime_eq_makespan, Scheduling.makespan_eq_sum, α]
    · simp [completionTime_eq_makespan, Scheduling.makespan_eq_sum, α, β]; norm_num
  · rw [Finset.card_singleton, Finset.card_pair hαβ]; norm_num
  · have hfilt : ({γ} : Finset Job).filter (fun z ↦ z.d ≤ 2) = {γ} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; norm_num [γ]
    intro x hx hmem
    have hfeas := (mem_feasibleSubsets_iff.mp hmem).2
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.1 with rfl | rfl
    · have hgap := (feasibleGap (insert α {γ})).2 hfeas 2 (by norm_num)
      rw [gap_insert_of_le (Finset.notMem_singleton.mpr hαγ) (by norm_num [α]),
        gap_def, workBefore_def, hfilt, Finset.sum_singleton] at hgap; norm_num [α, γ] at hgap
    · have hgap := (feasibleGap (insert β {γ})).2 hfeas 2 (by norm_num)
      rw [gap_insert_of_le (Finset.notMem_singleton.mpr hβγ) (by norm_num [β]),
        gap_def, workBefore_def, hfilt, Finset.sum_singleton] at hgap; norm_num [β, γ] at hgap

end Papers.arxiv_2607_16347
