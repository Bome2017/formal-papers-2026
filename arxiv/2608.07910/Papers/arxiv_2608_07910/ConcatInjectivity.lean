module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07910.ReturnPaths

import Mathlib.Data.Set.Card

/-!
# Concatenation Injectivity and Finiteness of Return-Path Counts

This module formalizes concatenations of first-return paths `ReturnPath`, proves branching
disjointness and injectivity of finite concatenations into the affine semigroup `affineComp`
(`\label{lem:injective}`), and proves finiteness of `returnPathSet m` ($b_m < \infty$).

## Main declarations

* `Papers.«arxiv-2608.07910».concatMults`,
  `Papers.«arxiv-2608.07910».forall_isAllowedMultiplier_concatMults`,
  `Papers.«arxiv-2608.07910».concatMults_prod_eq_qSlope_pow`: concatenated multiplier list of a
  finite sequence of first-return paths and its slope $q^{\sum_\gamma m_\gamma}$.
* `Papers.«arxiv-2608.07910».pullback_concatMults_subset_and_nonempty`,
  `Papers.«arxiv-2608.07910».affineComp_concatMults_injective`: pullback containment and
  nonemptiness, and injectivity of finite concatenations of `ReturnPath`s into `ℝ → ℝ`
  (`\label{lem:injective}`).
* `Papers.«arxiv-2608.07910».returnPathSet`, `Papers.«arxiv-2608.07910».returnPathSet_finite`,
  `Papers.«arxiv-2608.07910».returnPathCount`: finite set $\mathcal{R}_m$ and count $b_m$.

## Source correspondence

* Section 4 (Return Paths and Renewal): `\label{lem:injective}` (distinct finite concatenations
  give distinct affine maps) and finiteness of $b_m$.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2608_07910

/-- Concatenated multiplier list `(xs.map ReturnPath.mults).flatten` of a list of first-return
paths. -/
noncomputable def concatMults (xs : List ReturnPath) : List ℕ :=
  (xs.map ReturnPath.mults).flatten

/-- Definitional equality for `concatMults`. -/
theorem concatMults_def (xs : List ReturnPath) :
    concatMults xs = (xs.map ReturnPath.mults).flatten :=
  rfl

/-- Empty concatenation gives the empty multiplier list. -/
@[simp, grind =]
theorem concatMults_nil : concatMults [] = [] :=
  rfl

/-- Cons recurrence for `concatMults`. -/
@[simp, grind =]
theorem concatMults_cons (γ : ReturnPath) (xs : List ReturnPath) :
    concatMults (γ :: xs) = γ.mults ++ concatMults xs :=
  rfl

/-- Append law for `concatMults`. -/
@[simp, grind =]
theorem concatMults_append (xs ys : List ReturnPath) :
    concatMults (xs ++ ys) = concatMults xs ++ concatMults ys := by
  simp [concatMults_def]

/-- Every multiplier in `concatMults xs` is an allowed multiplier in `{2, 3, 5, 9, 14}`. -/
theorem forall_isAllowedMultiplier_concatMults (xs : List ReturnPath) :
    ∀ a ∈ concatMults xs, isAllowedMultiplier a := by
  intro a ha
  rw [concatMults_def, List.mem_flatten] at ha
  obtain ⟨ms, hms, ham⟩ := ha
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hms
  exact γ.forall_isAllowedMultiplier_mults a ham

/-- Every multiplier in `concatMults xs` is at least $2$. -/
theorem two_le_of_mem_concatMults (xs : List ReturnPath) : ∀ a ∈ concatMults xs, 2 ≤ a :=
  fun a ha ↦ two_le_of_isAllowedMultiplier (forall_isAllowedMultiplier_concatMults xs a ha)

/-- Total slope product of `concatMults xs` equals $q^{\sum_\gamma m_\gamma}$. -/
theorem concatMults_prod_eq_qSlope_pow (xs : List ReturnPath) :
    (concatMults xs).prod = qSlope ^ (xs.map ReturnPath.exp).sum := by
  induction xs with
  | nil => simp
  | cons γ xs ih =>
    rw [concatMults_cons, List.prod_append, γ.mults_prod_eq_qSlope_pow, ih, List.map_cons,
      List.sum_cons, pow_add]

/-- Every finite concatenation of return paths pulls $K_{i_*}$ back into $K_{i_*}$ nonemptily. -/
theorem pullback_concatMults_subset_and_nonempty (xs : List ReturnPath) :
    affineComp (concatMults xs) ⁻¹' stateInterval baseState.1 ⊆ stateInterval baseState.1 ∧
      (affineComp (concatMults xs) ⁻¹' stateInterval baseState.1).Nonempty := by
  induction xs with
  | nil =>
    simpa [concatMults_nil] using stateInterval_nonempty baseState.1
  | cons γ xs ih =>
    rw [concatMults_cons, preimage_affineComp_append]
    have hγ_sub :
        affineComp γ.mults ⁻¹' stateInterval baseState.1 ⊆ stateInterval baseState.1 := by
      have hsub := pullback_stateInterval_subset γ.states γ.alphas γ.isAllowedStep_states
      simpa [ReturnPath.mults_def, ReturnPath.states_zero, ReturnPath.states_last] using hsub
    refine ⟨(Set.preimage_mono ih.1).trans hγ_sub, ?_⟩
    obtain ⟨y, hy⟩ := ih.2
    have hQ : (γ.mults.prod : ℝ) ≠ 0 := by
      have h1 : 0 < γ.mults.prod := by
        rw [γ.mults_prod_eq_qSlope_pow]
        exact pow_pos qSlope_pos _
      exact Nat.cast_ne_zero.mpr h1.ne'
    refine ⟨(y + (affineIntercept γ.mults : ℝ)) / (γ.mults.prod : ℝ), ?_⟩
    rw [Set.mem_preimage, affineComp_eq_prod_mul_sub_intercept, mul_div_cancel₀ _ hQ,
      add_sub_cancel_right]
    exact hy

private lemma not_lt_blocks_of_choices_agree {γ₁ γ₂ : ReturnPath} (hlt : γ₁.blocks < γ₂.blocks)
    (hagree : ∀ k (hk₁ : k < γ₁.blocks) (hk₂ : k < γ₂.blocks),
      γ₁.choices ⟨k, hk₁⟩ = γ₂.choices ⟨k, hk₂⟩) : False := by
  have htr : blockTrace γ₁.choices ⟨γ₁.blocks, Nat.lt_succ_self γ₁.blocks⟩ =
      blockTrace γ₂.choices ⟨γ₁.blocks, Nat.lt_succ_of_lt hlt⟩ :=
    blockTrace_eq_of_eq_lt γ₁.choices γ₂.choices le_rfl hlt.le fun j hj₁ hj₂ _ ↦ hagree j hj₁ hj₂
  have hlast : blockTrace γ₁.choices ⟨γ₁.blocks, Nat.lt_succ_self γ₁.blocks⟩ = baseState :=
    γ₁.return_last
  have hmid : blockTrace γ₂.choices ⟨γ₁.blocks, Nat.lt_succ_of_lt hlt⟩ ≠ baseState :=
    γ₂.avoid_mid ⟨γ₁.blocks, hlt⟩ γ₁.blocks_pos
  exact hmid (htr.symm.trans hlast)

private lemma exists_first_diff_step {γ₁ γ₂ : ReturnPath} (hne : γ₁ ≠ γ₂) :
    ∃ s₀ : ℕ, ∃ hs₁ : s₀ < γ₁.steps, ∃ hs₂ : s₀ < γ₂.steps,
      (∀ s (hs₁' : s < γ₁.steps) (hs₂' : s < γ₂.steps), s < s₀ →
        γ₁.states ⟨s, Nat.lt_succ_of_lt hs₁'⟩ = γ₂.states ⟨s, Nat.lt_succ_of_lt hs₂'⟩ ∧
        γ₁.alphas ⟨s, hs₁'⟩ = γ₂.alphas ⟨s, hs₂'⟩) ∧
      γ₁.states ⟨s₀, Nat.lt_succ_of_lt hs₁⟩ = γ₂.states ⟨s₀, Nat.lt_succ_of_lt hs₂⟩ ∧
      γ₁.alphas ⟨s₀, hs₁⟩ = γ₂.alphas ⟨s₀, hs₂⟩ ∧
      γ₁.states ⟨s₀ + 1, Nat.succ_lt_succ hs₁⟩ ≠ γ₂.states ⟨s₀ + 1, Nat.succ_lt_succ hs₂⟩ := by
  classical
  have hhex : ∃ k : ℕ, ∃ hk₁ : k < γ₁.blocks, ∃ hk₂ : k < γ₂.blocks,
      γ₁.choices ⟨k, hk₁⟩ ≠ γ₂.choices ⟨k, hk₂⟩ := by
    by_contra! hall
    rcases lt_trichotomy γ₁.blocks γ₂.blocks with hlt | heq | hgt
    · exact not_lt_blocks_of_choices_agree hlt fun k hk₁ hk₂ ↦ hall k hk₁ hk₂
    · exact hne (ReturnPath.ext heq fun k hk₁ hk₂ ↦ hall k hk₁ hk₂)
    · exact not_lt_blocks_of_choices_agree hgt fun k hk₂ hk₁ ↦ (hall k hk₁ hk₂).symm
  let k₀ : ℕ := Nat.find hhex
  obtain ⟨hk₁₀, hk₂₀, hc₀⟩ := Nat.find_spec hhex
  have hblock_agree : ∀ j (hj₁ : j < γ₁.blocks) (hj₂ : j < γ₂.blocks), j < k₀ →
      γ₁.choices ⟨j, hj₁⟩ = γ₂.choices ⟨j, hj₂⟩ := by
    intro j hj₁ hj₂ hjk
    by_contra hne_j
    exact Nat.find_min hhex hjk ⟨hj₁, hj₂, hne_j⟩
  have htr_eq : blockTrace γ₁.choices ⟨k₀, Nat.lt_succ_of_lt hk₁₀⟩ =
      blockTrace γ₂.choices ⟨k₀, Nat.lt_succ_of_lt hk₂₀⟩ :=
    blockTrace_eq_of_eq_lt γ₁.choices γ₂.choices hk₁₀.le hk₂₀.le hblock_agree
  have htex : ∃ t : Fin blockSteps, γ₁.choices ⟨k₀, hk₁₀⟩ t ≠ γ₂.choices ⟨k₀, hk₂₀⟩ t := by
    by_contra! hall_t
    exact hc₀ (funext hall_t)
  have htex_nat : ∃ t : ℕ, ∃ ht : t < blockSteps,
      γ₁.choices ⟨k₀, hk₁₀⟩ ⟨t, ht⟩ ≠ γ₂.choices ⟨k₀, hk₂₀⟩ ⟨t, ht⟩ :=
    let ⟨t, ht⟩ := htex; ⟨t.val, t.isLt, ht⟩
  let t₀ : ℕ := Nat.find htex_nat
  obtain ⟨ht₀, hct₀⟩ := Nat.find_spec htex_nat
  have ht_agree : ∀ t (ht : t < blockSteps), t < t₀ →
      γ₁.choices ⟨k₀, hk₁₀⟩ ⟨t, ht⟩ = γ₂.choices ⟨k₀, hk₂₀⟩ ⟨t, ht⟩ := by
    intro t ht htt
    by_contra hne_t
    exact Nat.find_min htex_nat htt ⟨ht, hne_t⟩
  let s₀ : ℕ := k₀ * blockSteps + t₀
  have hs₁ : s₀ < γ₁.steps := by
    have h1 : (k₀ + 1) * blockSteps ≤ γ₁.steps := Nat.mul_le_mul_right blockSteps hk₁₀
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hs₂ : s₀ < γ₂.steps := by
    have h1 : (k₀ + 1) * blockSteps ≤ γ₂.steps := Nat.mul_le_mul_right blockSteps hk₂₀
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hstate_le : ∀ s (hs₁' : s < γ₁.steps) (hs₂' : s < γ₂.steps), s ≤ s₀ →
      γ₁.states ⟨s, Nat.lt_succ_of_lt hs₁'⟩ = γ₂.states ⟨s, Nat.lt_succ_of_lt hs₂'⟩ ∧
      γ₁.alphas ⟨s, hs₁'⟩ = γ₂.alphas ⟨s, hs₂'⟩ := by
    intro s hs₁' hs₂' hs_le
    let ks := s / blockSteps
    let ts := s % blockSteps
    have hks_le : ks ≤ k₀ := by
      have : ks * blockSteps ≤ s := Nat.div_mul_le_self s blockSteps
      by_contra hgt
      have hk1 : k₀ + 1 ≤ ks := by omega
      have hmul : (k₀ + 1) * blockSteps ≤ ks * blockSteps := Nat.mul_le_mul_right blockSteps hk1
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have hks₁ : ks < γ₁.blocks := lt_of_le_of_lt hks_le hk₁₀
    have hks₂ : ks < γ₂.blocks := lt_of_le_of_lt hks_le hk₂₀
    have hts : ts < blockSteps := Nat.mod_lt s one_le_blockSteps
    have htr_ks : blockTrace γ₁.choices ⟨ks, Nat.lt_succ_of_lt hks₁⟩ =
        blockTrace γ₂.choices ⟨ks, Nat.lt_succ_of_lt hks₂⟩ :=
      blockTrace_eq_of_eq_lt γ₁.choices γ₂.choices hks₁.le hks₂.le
        fun j hj₁ hj₂ hjk ↦ hblock_agree j hj₁ hj₂ (lt_of_lt_of_le hjk hks_le)
    have halpha_eq : γ₁.alphas ⟨s, hs₁'⟩ = γ₂.alphas ⟨s, hs₂'⟩ := by
      change chooseAssignment (blockTrace γ₁.choices ⟨ks, Nat.lt_succ_of_lt hks₁⟩).2 =
        chooseAssignment (blockTrace γ₂.choices ⟨ks, Nat.lt_succ_of_lt hks₂⟩).2
      rw [htr_ks]
    have hs_decomp : s = ks * blockSteps + ts := by
      have hdiv : blockSteps * ks + ts = s := Nat.div_add_mod s blockSteps
      rw [Nat.mul_comm] at hdiv
      exact hdiv.symm
    have hcs_eq : ∀ (γ : ReturnPath) (hs' : s < γ.steps) (hks : ks < γ.blocks),
        γ.states ⟨s, Nat.lt_succ_of_lt hs'⟩ =
          blockPathStates (blockTrace γ.choices ⟨ks, Nat.lt_succ_of_lt hks⟩).1
            (γ.choices ⟨ks, hks⟩) ⟨ts, Nat.lt_trans hts (Nat.lt_succ_self _)⟩ := by
      intro γ hs' hks
      have hfin : (⟨s, Nat.lt_succ_of_lt hs'⟩ : Fin (γ.steps + 1)) =
          ⟨ks * blockSteps + ts, by
            have h1 : (ks + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hks
            have h2 : ks * blockSteps + ts ≤ (ks + 1) * blockSteps := by
              rw [Nat.add_mul, one_mul]
              omega
            exact Nat.lt_succ_of_le (h2.trans h1)⟩ := Fin.ext hs_decomp
      rw [hfin]
      exact ReturnPath.states_mul_add γ ⟨ks, hks⟩ ⟨ts, Nat.lt_trans hts (Nat.lt_succ_self _)⟩
    rw [hcs_eq γ₁ hs₁' hks₁, hcs_eq γ₂ hs₂' hks₂, htr_ks]
    refine ⟨?_, halpha_eq⟩
    rcases lt_or_eq_of_le hks_le with hlt_k | heq_k
    · rw [hblock_agree ks hks₁ hks₂ hlt_k]
    · have hfin₁ : (⟨ks, hks₁⟩ : Fin γ₁.blocks) = ⟨k₀, hk₁₀⟩ := Fin.ext heq_k
      have hfin₂ : (⟨ks, hks₂⟩ : Fin γ₂.blocks) = ⟨k₀, hk₂₀⟩ := Fin.ext heq_k
      rw [hfin₁, hfin₂]
      rcases eq_or_ne ts 0 with hts0 | hts_pos
      · have hzero : (⟨ts, Nat.lt_trans hts (Nat.lt_succ_self _)⟩ : Fin (blockSteps + 1)) = 0 :=
          Fin.ext hts0
        rw [hzero, blockPathStates_zero, blockPathStates_zero]
      · obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero hts_pos
        have hsucc : (⟨ts, Nat.lt_trans hts (Nat.lt_succ_self _)⟩ : Fin (blockSteps + 1)) =
            (⟨t', by omega⟩ : Fin blockSteps).succ := Fin.ext ht'
        rw [hsucc, blockPathStates_succ, blockPathStates_succ]
        have hs₀_le : ks * blockSteps + ts ≤ k₀ * blockSteps + t₀ := hs_decomp ▸ hs_le
        rw [heq_k] at hs₀_le
        have hts_le : ts ≤ t₀ := by omega
        exact ht_agree t' (by omega) (by omega)
  have hnext_ne :
      γ₁.states ⟨s₀ + 1, Nat.succ_lt_succ hs₁⟩ ≠ γ₂.states ⟨s₀ + 1, Nat.succ_lt_succ hs₂⟩ := by
    have heq₁ : (⟨s₀ + 1, Nat.succ_lt_succ hs₁⟩ : Fin (γ₁.steps + 1)) =
        ⟨k₀ * blockSteps + (⟨t₀, ht₀⟩ : Fin blockSteps).succ.val, by
          have h1 : (k₀ + 1) * blockSteps ≤ γ₁.steps := Nat.mul_le_mul_right blockSteps hk₁₀
          rw [Nat.add_mul, one_mul] at h1
          change k₀ * blockSteps + (t₀ + 1) < γ₁.steps + 1
          omega⟩ := Fin.ext rfl
    have heq₂ : (⟨s₀ + 1, Nat.succ_lt_succ hs₂⟩ : Fin (γ₂.steps + 1)) =
        ⟨k₀ * blockSteps + (⟨t₀, ht₀⟩ : Fin blockSteps).succ.val, by
          have h1 : (k₀ + 1) * blockSteps ≤ γ₂.steps := Nat.mul_le_mul_right blockSteps hk₂₀
          rw [Nat.add_mul, one_mul] at h1
          change k₀ * blockSteps + (t₀ + 1) < γ₂.steps + 1
          omega⟩ := Fin.ext rfl
    rw [heq₁, heq₂, ReturnPath.states_mul_add γ₁ ⟨k₀, hk₁₀⟩,
      ReturnPath.states_mul_add γ₂ ⟨k₀, hk₂₀⟩, blockPathStates_succ, blockPathStates_succ]
    exact hct₀
  exact ⟨s₀, hs₁, hs₂, fun s hs₁' hs₂' hlt ↦ hstate_le s hs₁' hs₂' hlt.le,
    (hstate_le s₀ hs₁ hs₂ le_rfl).1, (hstate_le s₀ hs₁ hs₂ le_rfl).2, hnext_ne⟩

private lemma list_range_split {n s₀ : ℕ} (hs₀ : s₀ < n) :
    List.range n = List.range s₀ ++ [s₀] ++ (List.range (n - (s₀ + 1))).map (s₀ + 1 + ·) := by
  have hlen : n = (s₀ + 1) + (n - (s₀ + 1)) := by omega
  conv_lhs => rw [hlen, List.range_add, List.range_succ]

private lemma split_mults_at (γ : ReturnPath) {s₀ : ℕ} (hs₀ : s₀ < γ.steps) :
    γ.mults =
      (List.ofFn fun t : Fin s₀ ↦
        multiplier (γ.alphas ⟨t.val, lt_trans t.isLt hs₀⟩)
          (γ.states ⟨t.val, Nat.lt_succ_of_lt (lt_trans t.isLt hs₀)⟩)) ++
        multiplier (γ.alphas ⟨s₀, hs₀⟩) (γ.states ⟨s₀, Nat.lt_succ_of_lt hs₀⟩) ::
          pathMultipliers (fun k : Fin (γ.steps - (s₀ + 1) + 1) ↦
            γ.states ⟨s₀ + 1 + k.val, by omega⟩)
            (fun t : Fin (γ.steps - (s₀ + 1)) ↦ γ.alphas ⟨s₀ + 1 + t.val, by omega⟩) := by
  let f : ℕ → ℕ := fun i ↦
    if hi : i < γ.steps then
      multiplier (γ.alphas ⟨i, hi⟩) (γ.states ⟨i, Nat.lt_succ_of_lt hi⟩)
    else 0
  have hmain : γ.mults = (List.range γ.steps).map f := by
    rw [ReturnPath.mults_def, pathMultipliers_def]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < γ.steps := by simpa using hi₁
    simp [f, hi]
  rw [hmain, list_range_split hs₀, List.map_append, List.map_append, List.map_singleton,
    List.append_assoc]
  congr 1
  · refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < s₀ := by simpa using hi₁
    simp [f, lt_trans hi hs₀]
  · simp only [List.singleton_append, f, hs₀, ↓reduceDIte, List.map_map]
    congr 1
    rw [pathMultipliers_def]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < γ.steps - (s₀ + 1) := by simpa using hi₁
    have hlt : s₀ + 1 + i < γ.steps := by omega
    simp [hlt]

private lemma pullback_tail_subset_state (γ : ReturnPath) {s₀ : ℕ} (hs₀ : s₀ < γ.steps)
    (xs : List ReturnPath) :
    affineComp
        (pathMultipliers
          (fun k : Fin (γ.steps - (s₀ + 1) + 1) ↦ γ.states ⟨s₀ + 1 + k.val, by omega⟩)
          (fun t : Fin (γ.steps - (s₀ + 1)) ↦ γ.alphas ⟨s₀ + 1 + t.val, by omega⟩) ++
          concatMults xs) ⁻¹' stateInterval baseState.1 ⊆
      stateInterval (γ.states ⟨s₀ + 1, Nat.succ_lt_succ hs₀⟩) := by
  let st' : Fin (γ.steps - (s₀ + 1) + 1) → Fin 19 :=
    fun k ↦ γ.states ⟨s₀ + 1 + k.val, by omega⟩
  let al' : Fin (γ.steps - (s₀ + 1)) → Fin 4 :=
    fun t ↦ γ.alphas ⟨s₀ + 1 + t.val, by omega⟩
  have hpath' : ∀ t : Fin (γ.steps - (s₀ + 1)),
      IsAllowedStep (al' t) (st' t.castSucc) (st' t.succ) := fun t ↦ by
    have hs_lt : s₀ + 1 + t.val < γ.steps := by omega
    have hcs : st' t.castSucc = γ.states (⟨s₀ + 1 + t.val, hs_lt⟩ : Fin γ.steps).castSucc := rfl
    have hsc : st' t.succ = γ.states (⟨s₀ + 1 + t.val, hs_lt⟩ : Fin γ.steps).succ := rfl
    rw [hcs, hsc]
    exact γ.isAllowedStep_states ⟨s₀ + 1 + t.val, hs_lt⟩
  have hlast : st' (Fin.last (γ.steps - (s₀ + 1))) = baseState.1 := by
    have hfl : (⟨s₀ + 1 + (Fin.last (γ.steps - (s₀ + 1))).val, by
        simp only [Fin.val_last]; omega⟩ : Fin (γ.steps + 1)) = Fin.last γ.steps := by
      ext
      simp only [Fin.val_last]
      omega
    change γ.states _ = baseState.1
    rw [hfl, γ.states_last]
  have hsub_tail := pullback_stateInterval_subset st' al' hpath'
  rw [hlast] at hsub_tail
  have hxs := (pullback_concatMults_subset_and_nonempty xs).1
  rw [preimage_affineComp_append]
  exact (Set.preimage_mono hxs).trans hsub_tail

private lemma disjoint_pullback_two_distinct {γ₁ γ₂ : ReturnPath} (hne : γ₁ ≠ γ₂)
    (xs₁ xs₂ : List ReturnPath) :
    Disjoint
      (affineComp (concatMults (γ₁ :: xs₁)) ⁻¹' stateInterval baseState.1)
      (affineComp (concatMults (γ₂ :: xs₂)) ⁻¹' stateInterval baseState.1) := by
  obtain ⟨s₀, hs₁, hs₂, hprefix, hs₀_state, hs₀_alpha, hnext_ne⟩ := exists_first_diff_step hne
  let pref := List.ofFn fun t : Fin s₀ ↦
    multiplier (γ₁.alphas ⟨t.val, lt_trans t.isLt hs₁⟩)
      (γ₁.states ⟨t.val, Nat.lt_succ_of_lt (lt_trans t.isLt hs₁)⟩)
  have hpref₂ :
      (List.ofFn fun t : Fin s₀ ↦
        multiplier (γ₂.alphas ⟨t.val, lt_trans t.isLt hs₂⟩)
          (γ₂.states ⟨t.val, Nat.lt_succ_of_lt (lt_trans t.isLt hs₂)⟩)) = pref := by
    refine List.ext_getElem (by simp [pref]) fun i hi₂ hi₁ ↦ ?_
    have hi : i < s₀ := by simpa using hi₂
    obtain ⟨hst, hal⟩ := hprefix i (lt_trans hi hs₁) (lt_trans hi hs₂) hi
    simp only [pref, List.getElem_ofFn]
    rw [hst, hal]
  let a : ℕ := multiplier (γ₁.alphas ⟨s₀, hs₁⟩) (γ₁.states ⟨s₀, Nat.lt_succ_of_lt hs₁⟩)
  have ha_pos : 0 < a := multiplier_pos _ _
  have ha₂ : multiplier (γ₂.alphas ⟨s₀, hs₂⟩) (γ₂.states ⟨s₀, Nat.lt_succ_of_lt hs₂⟩) = a := by
    rw [← hs₀_state, ← hs₀_alpha]
  let tail₁ :=
    pathMultipliers (fun k : Fin (γ₁.steps - (s₀ + 1) + 1) ↦ γ₁.states ⟨s₀ + 1 + k.val, by omega⟩)
      (fun t : Fin (γ₁.steps - (s₀ + 1)) ↦ γ₁.alphas ⟨s₀ + 1 + t.val, by omega⟩) ++
      concatMults xs₁
  let tail₂ :=
    pathMultipliers (fun k : Fin (γ₂.steps - (s₀ + 1) + 1) ↦ γ₂.states ⟨s₀ + 1 + k.val, by omega⟩)
      (fun t : Fin (γ₂.steps - (s₀ + 1)) ↦ γ₂.alphas ⟨s₀ + 1 + t.val, by omega⟩) ++
      concatMults xs₂
  have hcm₁ : concatMults (γ₁ :: xs₁) = pref ++ a :: tail₁ := by
    rw [concatMults_cons, split_mults_at γ₁ hs₁, List.append_assoc, List.cons_append]
  have hcm₂ : concatMults (γ₂ :: xs₂) = pref ++ a :: tail₂ := by
    rw [concatMults_cons, split_mults_at γ₂ hs₂, hpref₂, ha₂, List.append_assoc, List.cons_append]
  rw [hcm₁, hcm₂]
  exact disjoint_preimage_affineComp_of_branch ha_pos hnext_ne
    (pullback_tail_subset_state γ₁ hs₁ xs₁) (pullback_tail_subset_state γ₂ hs₂ xs₂)

/-- **Injectivity of finite concatenations (`\label{lem:injective}`).** Distinct finite lists of
first-return paths produce distinct affine maps `affineComp (concatMults xs)`. -/
theorem affineComp_concatMults_injective : Injective (fun xs ↦ affineComp (concatMults xs)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    dsimp only at h
    cases ys with
    | nil => rfl
    | cons γ ys =>
      have hprod := (affineComp_eq_iff (concatMults []) (concatMults (γ :: ys))).mp h |>.1
      rw [concatMults_prod_eq_qSlope_pow, concatMults_prod_eq_qSlope_pow, List.map_nil,
        List.sum_nil, pow_zero, List.map_cons, List.sum_cons] at hprod
      have hpow : 1 < qSlope ^ (γ.exp + (ys.map ReturnPath.exp).sum) :=
        one_lt_pow₀ one_lt_qSlope (by have := γ.one_le_exp; omega)
      omega
  | cons γ₁ xs ih =>
    intro ys h
    dsimp only at h
    cases ys with
    | nil =>
      have hprod := (affineComp_eq_iff (concatMults (γ₁ :: xs)) (concatMults [])).mp h |>.1
      rw [concatMults_prod_eq_qSlope_pow, concatMults_prod_eq_qSlope_pow, List.map_nil,
        List.sum_nil, pow_zero, List.map_cons, List.sum_cons] at hprod
      have hpow : 1 < qSlope ^ (γ₁.exp + (xs.map ReturnPath.exp).sum) :=
        one_lt_pow₀ one_lt_qSlope (by have := γ₁.one_le_exp; omega)
      omega
    | cons γ₂ ys =>
      have hγ : γ₁ = γ₂ := by
        by_contra hne
        have hdisj := disjoint_pullback_two_distinct hne xs ys
        have hne_set :
            (affineComp (concatMults (γ₁ :: xs)) ⁻¹' stateInterval baseState.1).Nonempty :=
          (pullback_concatMults_subset_and_nonempty (γ₁ :: xs)).2
        rw [h] at hne_set hdisj
        exact Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne_set) hdisj
      subst hγ
      have htail : affineComp (concatMults xs) = affineComp (concatMults ys) := by
        have hpair := (affineComp_eq_iff (concatMults (γ₁ :: xs)) (concatMults (γ₁ :: ys))).mp h
        rw [concatMults_cons, concatMults_cons, List.prod_append, List.prod_append,
          affineIntercept_append, affineIntercept_append] at hpair
        have hq : 0 < γ₁.mults.prod := by
          rw [γ₁.mults_prod_eq_qSlope_pow]
          exact pow_pos qSlope_pos _
        have hprod_tail : (concatMults xs).prod = (concatMults ys).prod :=
          Nat.mul_left_cancel hq hpair.1
        have hint_tail : affineIntercept (concatMults xs) = affineIntercept (concatMults ys) := by
          rw [hprod_tail] at hpair
          exact Nat.add_left_cancel hpair.2
        exact (affineComp_eq_iff (concatMults xs) (concatMults ys)).mpr ⟨hprod_tail, hint_tail⟩
      exact congrArg (γ₁ :: ·) (ih htail)

/-- Set of first-return paths `γ : ReturnPath` with slope exponent `m`. -/
def returnPathSet (m : ℕ) : Set ReturnPath :=
  {γ : ReturnPath | γ.exp = m}

/-- Definitional equality for `returnPathSet`. -/
theorem returnPathSet_def (m : ℕ) : returnPathSet m = {γ : ReturnPath | γ.exp = m} :=
  rfl

/-- Membership characterization for `returnPathSet`. -/
@[simp, grind =]
theorem mem_returnPathSet_iff {m : ℕ} {γ : ReturnPath} : γ ∈ returnPathSet m ↔ γ.exp = m :=
  Iff.rfl

/-- For `m = 0`, `returnPathSet 0 = ∅`. -/
@[simp, grind =]
theorem returnPathSet_zero : returnPathSet 0 = ∅ := by
  ext γ
  have h1 := γ.one_le_exp
  simp only [mem_returnPathSet_iff, Set.mem_empty_iff_false, iff_false]
  omega

private lemma fin_heq_apply {α : Type*} {b₁ b₂ : ℕ} (hb : b₁ = b₂)
    {f₁ : Fin b₁ → α} {f₂ : Fin b₂ → α} (hf : f₁ ≍ f₂) (k : ℕ) (hk₁ : k < b₁) (hk₂ : k < b₂) :
    f₁ ⟨k, hk₁⟩ = f₂ ⟨k, hk₂⟩ := by
  subst hb
  exact congrFun (eq_of_heq hf) ⟨k, hk₁⟩

/-- Every `returnPathSet m` is finite since `γ.blocks ≤ 69 * m`. -/
theorem returnPathSet_finite (m : ℕ) : (returnPathSet m).Finite := by
  let U := Σ r : Fin (69 * m + 1), Fin r.val → Fin blockSteps → Fin 19
  let f : returnPathSet m → U := fun ⟨γ, hγ⟩ ↦
    ⟨⟨γ.blocks, Nat.lt_succ_of_le (hγ ▸ γ.blocks_le_sixty_nine_mul_exp)⟩, γ.choices⟩
  have hf : Injective f := by
    rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ heq
    have hb : γ₁.blocks = γ₂.blocks := by
      simpa [f] using congrArg (fun u : U ↦ u.1.val) heq
    have hc : ∀ k (hk₁ : k < γ₁.blocks) (hk₂ : k < γ₂.blocks),
        γ₁.choices ⟨k, hk₁⟩ = γ₂.choices ⟨k, hk₂⟩ := by
      have hdep : γ₁.choices ≍ γ₂.choices := by
        simpa [f] using (Sigma.ext_iff.mp heq).2
      exact fin_heq_apply hb hdep
    exact Subtype.ext (ReturnPath.ext hb hc)
  have : Finite U := inferInstance
  exact Finite.of_injective f hf

/-- Count $b_m = |\mathcal{R}_m|$ of first-return paths having slope $q^m$. -/
noncomputable def returnPathCount (m : ℕ) : ℕ :=
  (returnPathSet m).ncard

/-- Definitional equality for `returnPathCount`. -/
theorem returnPathCount_def (m : ℕ) : returnPathCount m = (returnPathSet m).ncard :=
  rfl

/-- At exponent $m = 0$, $b_0 = 0$. -/
@[simp, grind =]
theorem returnPathCount_zero : returnPathCount 0 = 0 := by
  rw [returnPathCount_def, returnPathSet_zero, Set.ncard_empty]

end Papers.arxiv_2608_07910
