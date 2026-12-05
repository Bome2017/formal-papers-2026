module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.StepExposure

import Mathlib.Tactic.Positivity

/-!
# One-Step Matching Martingale Concentration (Lemma 3.6)

Formalizes the one-step concentration tail bounds for the weight Markov chain $P$ via sequential
pair exposure (`StepExposure`) and matching-switch coupling (Lemma 3.6) from Section 3.1 of
Emile Anand, Elia Gorokhovsky, Jennifer
Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random
Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.weightChainMarkovKernel_upper_tail`,
  `Papers.arxiv_2608_18536.weightChainMarkovKernel_lower_tail`,
  `Papers.arxiv_2608_18536.weightChainMarkovKernel_upper_tail_lt`,
  `Papers.arxiv_2608_18536.weightChainMarkovKernel_lower_tail_lt`: Lemma 3.6.

## Source correspondence

* `arxiv_ver.tex`, Section 3.1 (lines 773–798).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

private lemma partnerAt_not_mem_pair {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    {v : Fin n} (p : Fin n × Fin n) (hmem : ∃ u, p = orderedPairAt hn σ u)
    (hv1 : v ≠ p.1) (hv2 : v ≠ p.2) :
    partnerAt hn σ v ≠ p.1 ∧ partnerAt hn σ v ≠ p.2 := by
  rcases hmem with ⟨u, rfl⟩
  constructor <;> intro heq <;>
    [have hp := pairIndexAt_eq_of_mem hn σ (Or.inl heq);
     have hp := pairIndexAt_eq_of_mem hn σ (Or.inr heq)] <;>
    (rw [pairIndexAt_eq_of_mem hn σ (mem_orderedPairAt_partnerAt hn σ v),
      pairIndexAt_eq_iff_orderedPairAt_eq] at hp
     rcases mem_orderedPairAt hn σ v with hv | hv <;> rw [hp] at hv <;>
       [exact hv1 hv; exact hv2 hv])

private lemma permFiber_succ_map {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) {i : ℕ}
    (hi : i < w₀.1) (ω₁ ω₂ : StepOutcome n)
    (hord : ∀ j : Fin w₀.1, j.1 < i →
      orderedPairAt hn ω₁.1 (vertIdx w₀ j) = orderedPairAt hn ω₂.1 (vertIdx w₀ j))
    (τ : Equiv.Perm (Fin n))
    (hfix : ∀ j : Fin w₀.1, j.1 < i →
      τ (orderedPairAt hn ω₁.1 (vertIdx w₀ j)).1 = (orderedPairAt hn ω₁.1 (vertIdx w₀ j)).1 ∧
      τ (orderedPairAt hn ω₁.1 (vertIdx w₀ j)).2 = (orderedPairAt hn ω₁.1 (vertIdx w₀ j)).2)
    (hpair : (τ (orderedPairAt hn ω₁.1 (vertIdx w₀ ⟨i, hi⟩)).1,
        τ (orderedPairAt hn ω₁.1 (vertIdx w₀ ⟨i, hi⟩)).2) =
      orderedPairAt hn ω₂.1 (vertIdx w₀ ⟨i, hi⟩))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ permFiber hn w₀ (i + 1) ω₁) :
    τ * σ ∈ permFiber hn w₀ (i + 1) ω₂ ∧
    revealedSlots hn w₀ (i + 1) (τ * σ) = revealedSlots hn w₀ (i + 1) σ := by
  let v := vertIdx w₀ ⟨i, hi⟩
  have hslot_v : pairIndexAt hn (τ * σ) v = pairIndexAt hn σ v := by
    have hσv : orderedPairAt hn σ v = orderedPairAt hn ω₁.1 v :=
      (mem_permFiber_iff hn w₀ (i + 1) ω₁ σ).mp hσ ⟨i, hi⟩ (Nat.lt_succ_self i)
    have h1 : τ (orderedPairAt hn ω₁.1 v).1 = (orderedPairAt hn ω₂.1 v).1 := congrArg Prod.fst hpair
    have h2 : τ (orderedPairAt hn ω₁.1 v).2 = (orderedPairAt hn ω₂.1 v).2 := congrArg Prod.snd hpair
    apply pairIndexAt_eq_of_mem hn (τ * σ)
    rcases mem_orderedPairAt hn ω₂.1 v with hv | hv
    · left; nth_rw 1 [hv]; rw [← h1, ← hσv]; rfl
    · right; nth_rw 1 [hv]; rw [← h2, ← hσv]; rfl
  have hslot_j (j : Fin w₀.1) (hj : j.1 < i) :
      pairIndexAt hn (τ * σ) (vertIdx w₀ j) = pairIndexAt hn σ (vertIdx w₀ j) := by
    have hσj := (mem_permFiber_iff hn w₀ (i + 1) ω₁ σ).mp hσ j (Nat.lt_succ_of_lt hj)
    have hvfix : τ (vertIdx w₀ j) = vertIdx w₀ j := by
      rcases mem_orderedPairAt hn ω₁.1 (vertIdx w₀ j) with hv | hv <;> rw [hv]
      · exact (hfix j hj).1
      · exact (hfix j hj).2
    apply pairIndexAt_eq_of_mem hn (τ * σ)
    rcases mem_orderedPairAt hn σ (vertIdx w₀ j) with hv | hv
    · left; exact hvfix.symm.trans (congrArg τ hv)
    · right; exact hvfix.symm.trans (congrArg τ hv)
  refine ⟨(mem_permFiber_iff hn w₀ (i + 1) ω₂ (τ * σ)).mpr fun j hj ↦ ?_, ?_⟩
  · by_cases hji : j.1 < i
    · have hσj := (mem_permFiber_iff hn w₀ (i + 1) ω₁ σ).mp hσ j (Nat.lt_succ_of_lt hji)
      have h1 : τ (orderedPairAt hn σ (vertIdx w₀ j)).1 =
          (orderedPairAt hn σ (vertIdx w₀ j)).1 := by rw [hσj]; exact (hfix j hji).1
      have h2 : τ (orderedPairAt hn σ (vertIdx w₀ j)).2 =
          (orderedPairAt hn σ (vertIdx w₀ j)).2 := by rw [hσj]; exact (hfix j hji).2
      have h1' : (orderedPairAt hn σ (vertIdx w₀ j)).1 =
          σ (pairFirstIdx (pairIndexAt hn σ (vertIdx w₀ j))) :=
        congrArg Prod.fst (orderedPairAt_def hn σ _)
      have h2' : (orderedPairAt hn σ (vertIdx w₀ j)).2 =
          σ (pairSecondIdx (pairIndexAt hn σ (vertIdx w₀ j))) :=
        congrArg Prod.snd (orderedPairAt_def hn σ _)
      rw [orderedPairAt_def, hslot_j j hji]
      simp only [Equiv.Perm.mul_apply]
      rw [← h1', ← h2', h1, h2]
      exact hσj.trans (hord j hji)
    · rw [show vertIdx w₀ j = v from Fin.ext (by simp only [v, vertIdx_val]; omega)]
      have hσv := (mem_permFiber_iff hn w₀ (i + 1) ω₁ σ).mp hσ ⟨i, hi⟩ (Nat.lt_succ_self i)
      have h1' : (orderedPairAt hn σ v).1 = σ (pairFirstIdx (pairIndexAt hn σ v)) :=
        congrArg Prod.fst (orderedPairAt_def hn σ v)
      have h2' : (orderedPairAt hn σ v).2 = σ (pairSecondIdx (pairIndexAt hn σ v)) :=
        congrArg Prod.snd (orderedPairAt_def hn σ v)
      rw [orderedPairAt_def, hslot_v]
      simp only [Equiv.Perm.mul_apply]
      rw [← h1', ← h2']
      change (τ (orderedPairAt hn σ (vertIdx w₀ ⟨i, hi⟩)).1,
        τ (orderedPairAt hn σ (vertIdx w₀ ⟨i, hi⟩)).2) = orderedPairAt hn ω₂.1 v
      rw [hσv]
      exact hpair
  · ext k
    simp only [mem_revealedSlots_iff]
    constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
    · by_cases hji : j.1 < i
      · exact (hslot_j j hji).symm
      · rw [show vertIdx w₀ j = v from Fin.ext (by simp only [v, vertIdx_val]; omega), hslot_v]
    · by_cases hji : j.1 < i
      · exact hslot_j j hji
      · rw [show vertIdx w₀ j = v from Fin.ext (by simp only [v, vertIdx_val]; omega), hslot_v]

private lemma revealedRecords_succ {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) {i : ℕ}
    (hi : i < w₀.1) (ω : StepOutcome n) :
    revealedRecords hn w₀ (i + 1) ω =
      insert (pairStepRecord hn ω (vertIdx w₀ ⟨i, hi⟩)) (revealedRecords hn w₀ i ω) := by
  ext r
  simp only [Finset.mem_insert, mem_revealedRecords_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hji : j.1 < i
    · right; exact ⟨j, hji, rfl⟩
    · left; rw [show vertIdx w₀ j = vertIdx w₀ ⟨i, hi⟩ from
        Fin.ext (by simp only [vertIdx_val]; omega)]
  · rintro (rfl | ⟨j, hji, rfl⟩)
    · exact ⟨⟨i, hi⟩, Nat.lt_succ_self i, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hji, rfl⟩

private lemma pairStepRecord_notMem_revealedRecords {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1))
    {i : ℕ} {ω : StepOutcome n} {v : Fin n}
    (hnot : ∀ j : Fin w₀.1, j.1 < i →
      v ≠ (orderedPairAt hn ω.1 (vertIdx w₀ j)).1 ∧
      v ≠ (orderedPairAt hn ω.1 (vertIdx w₀ j)).2) :
    pairStepRecord hn ω v ∉ revealedRecords hn w₀ i ω := fun hm ↦ by
  rcases (mem_revealedRecords_iff hn w₀ i ω _).mp hm with ⟨j, hji, heq⟩
  have hop : orderedPairAt hn ω.1 (vertIdx w₀ j) = orderedPairAt hn ω.1 v := congrArg Prod.fst heq
  rcases mem_orderedPairAt hn ω.1 v with hv | hv <;> rw [← hop] at hv
  · exact (hnot j hji).1 hv
  · exact (hnot j hji).2 hv

private lemma unrevealedExpected_switch_abs_le_two {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {i : ℕ} (hi : i < w₀.1) (ωA : StepOutcome n)
    (τ : Equiv.Perm (Fin n)) (uB : Fin n)
    (hτ_supp : ∀ x : Fin n, x ≠ vertIdx w₀ ⟨i, hi⟩ →
      x ≠ partnerAt hn ωA.1 (vertIdx w₀ ⟨i, hi⟩) → x ≠ uB → τ x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ permFiber hn w₀ (i + 1) ωA)
    (hslots : revealedSlots hn w₀ (i + 1) (τ * σ) = revealedSlots hn w₀ (i + 1) σ) :
    |unrevealedExpected hn K w₀ (i + 1) (τ * σ) -
      unrevealedExpected hn K w₀ (i + 1) σ| ≤ 2 := by
  let v := vertIdx w₀ ⟨i, hi⟩; let uA := partnerAt hn ωA.1 v
  let f : Equiv.Perm (Fin n) → Fin (n / 2) → ℝ := fun σ' k ↦ expectedTwoBitWeight K
    (canonicalWeightString n w₀.1 (σ' (pairFirstIdx k)),
     canonicalWeightString n w₀.1 (σ' (pairSecondIdx k)))
  rw [show unrevealedExpected hn K w₀ (i + 1) (τ * σ) - unrevealedExpected hn K w₀ (i + 1) σ =
      ∑ k ∈ Finset.univ \ revealedSlots hn w₀ (i + 1) σ, (f (τ * σ) k - f σ k) from by
    simp only [unrevealedExpected_def, hslots, Finset.sum_sub_distrib, f]]
  let kB := pairIndexAt hn σ uB
  have hvanish : ∀ k ∈ Finset.univ \ revealedSlots hn w₀ (i + 1) σ, k ≠ kB →
      f (τ * σ) k - f σ k = 0 := by
    intro k hk hnkB
    have hkv : k ≠ pairIndexAt hn σ v := fun heq ↦ (Finset.mem_sdiff.mp hk).2
      ((mem_revealedSlots_iff hn w₀ (i + 1) σ k).mpr ⟨⟨i, hi⟩, Nat.lt_succ_self i, heq.symm⟩)
    have hkuA : k ≠ pairIndexAt hn σ uA := by
      have hσv := (mem_permFiber_iff hn w₀ (i + 1) ωA σ).mp hσ ⟨i, hi⟩ (Nat.lt_succ_self i)
      have hmem : uA = σ (pairFirstIdx (pairIndexAt hn σ v)) ∨
          uA = σ (pairSecondIdx (pairIndexAt hn σ v)) := by
        rcases mem_orderedPairAt_partnerAt hn ωA.1 v with hu | hu <;>
          rw [← hσv] at hu <;> [left; right] <;> exact hu
      rwa [pairIndexAt_eq_of_mem hn σ hmem]
    have hfix1 := hτ_supp (σ (pairFirstIdx k))
      (fun h ↦ hkv (pairIndexAt_eq_of_mem hn σ (Or.inl h.symm)).symm)
      (fun h ↦ hkuA (pairIndexAt_eq_of_mem hn σ (Or.inl h.symm)).symm)
      (fun h ↦ hnkB (pairIndexAt_eq_of_mem hn σ (Or.inl h.symm)).symm)
    have hfix2 := hτ_supp (σ (pairSecondIdx k))
      (fun h ↦ hkv (pairIndexAt_eq_of_mem hn σ (Or.inr h.symm)).symm)
      (fun h ↦ hkuA (pairIndexAt_eq_of_mem hn σ (Or.inr h.symm)).symm)
      (fun h ↦ hnkB (pairIndexAt_eq_of_mem hn σ (Or.inr h.symm)).symm)
    simp [f, Equiv.Perm.mul_apply, hfix1, hfix2]
  by_cases hkB : kB ∈ Finset.univ \ revealedSlots hn w₀ (i + 1) σ
  · rw [Finset.sum_eq_single kB (fun k hk hne ↦ hvanish k hk hne) (fun h ↦ absurd hkB h)]
    exact abs_expectedTwoBitWeight_sub_le_two hK _ _
  · rw [Finset.sum_eq_zero fun k hk ↦ hvanish k hk (fun heq ↦ hkB (heq ▸ hk)), abs_zero]
    norm_num

section MeasureSection


private lemma condExp_fiber_diff_le_four {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {i : ℕ} (hi : i < w₀.1)
    {ωA ωB : StepOutcome n}
    (hωA : ωA ∈ (oneStepPMF hK w₀).support) (hωB : ωB ∈ (oneStepPMF hK w₀).support)
    (hpref : revealPrefix hn w₀ i ωA = revealPrefix hn w₀ i ωB) :
    |(oneStepPMF hK w₀).toMeasure[nextWeightReal | revealFiltration hn w₀ (i + 1)] ωA -
        (oneStepPMF hK w₀).toMeasure[nextWeightReal | revealFiltration hn w₀ (i + 1)] ωB| ≤ 4 := by
  let v := vertIdx w₀ ⟨i, hi⟩
  by_cases hseen : ∃ j : Fin w₀.1, j.1 < i ∧
      (v = (orderedPairAt hn ωA.1 (vertIdx w₀ j)).1 ∨
       v = (orderedPairAt hn ωA.1 (vertIdx w₀ j)).2)
  · rcases hseen with ⟨j, hj, hv⟩
    have hj_rec : pairStepRecord hn ωA (vertIdx w₀ j) = pairStepRecord hn ωB (vertIdx w₀ j) := by
      simpa only [revealPrefix_apply, hj, ↓reduceIte, Option.some.injEq] using congrFun hpref j
    have hj_ord : orderedPairAt hn ωA.1 (vertIdx w₀ j) = orderedPairAt hn ωB.1 (vertIdx w₀ j) :=
      congrArg Prod.fst hj_rec
    have hvA := pairIndexAt_eq_of_mem hn ωA.1 hv
    have hvB := pairIndexAt_eq_of_mem hn ωB.1 (hj_ord ▸ hv)
    have hv_rec : pairStepRecord hn ωA v = pairStepRecord hn ωB v := by
      simpa only [pairStepRecord_def, orderedPairAt_def, hvA, hvB] using hj_rec
    have hpref1 : revealPrefix hn w₀ (i + 1) ωA = revealPrefix hn w₀ (i + 1) ωB := by
      funext r; simp only [revealPrefix_apply]
      split_ifs with hr
      · by_cases hr' : r.1 < i
        · simpa only [revealPrefix_apply, hr', ↓reduceIte] using congrFun hpref r
        · rw [show vertIdx w₀ r = v from Fin.ext (by simp only [v, vertIdx_val]; omega), hv_rec]
      · rfl
    rw [eq_of_stronglyMeasurable_revealFiltration hn w₀ (i + 1) stronglyMeasurable_condExp hpref1,
      sub_self, abs_zero]
    norm_num
  · push Not at hseen
    have hord_pre : ∀ j : Fin w₀.1, j.1 < i →
        orderedPairAt hn ωA.1 (vertIdx w₀ j) = orderedPairAt hn ωB.1 (vertIdx w₀ j) :=
      fun j hj ↦ congrArg Prod.fst (by
        simpa only [revealPrefix_apply, hj, ↓reduceIte, Option.some.injEq, pairStepRecord_def]
          using congrFun hpref j)
    let uA := partnerAt hn ωA.1 v; let uB := partnerAt hn ωB.1 v
    have huA_ne : uA ≠ v := partnerAt_ne hn ωA.1 v
    have huB_ne : uB ≠ v := partnerAt_ne hn ωB.1 v
    have huA_not (j : Fin w₀.1) (hj : j.1 < i) :
        uA ≠ (orderedPairAt hn ωA.1 (vertIdx w₀ j)).1 ∧
        uA ≠ (orderedPairAt hn ωA.1 (vertIdx w₀ j)).2 :=
      partnerAt_not_mem_pair hn ωA.1 _ ⟨_, rfl⟩ (hseen j hj).1 (hseen j hj).2
    have huB_not (j : Fin w₀.1) (hj : j.1 < i) :
        uB ≠ (orderedPairAt hn ωA.1 (vertIdx w₀ j)).1 ∧
        uB ≠ (orderedPairAt hn ωA.1 (vertIdx w₀ j)).2 := by
      rw [hord_pre j hj]
      have hnot := hseen j hj; rw [hord_pre j hj] at hnot
      exact partnerAt_not_mem_pair hn ωB.1 _ ⟨_, rfl⟩ hnot.1 hnot.2
    let τ : Equiv.Perm (Fin n) :=
      if (slotOf hn ωA.1 v).2 = (slotOf hn ωB.1 v).2 then Equiv.swap uA uB
      else Equiv.swap v uB * Equiv.swap uA uB
    have hτ_supp : ∀ x : Fin n, x ≠ v → x ≠ uA → x ≠ uB → τ x = x := fun x h1 h2 h3 ↦ by
      dsimp [τ]; split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne h2 h3
      · simp [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h3]
    have hτ_fix (j : Fin w₀.1) (hj : j.1 < i) :
        τ (orderedPairAt hn ωA.1 (vertIdx w₀ j)).1 = (orderedPairAt hn ωA.1 (vertIdx w₀ j)).1 ∧
        τ (orderedPairAt hn ωA.1 (vertIdx w₀ j)).2 = (orderedPairAt hn ωA.1 (vertIdx w₀ j)).2 :=
      ⟨hτ_supp _ (hseen j hj).1.symm (huA_not j hj).1.symm (huB_not j hj).1.symm,
       hτ_supp _ (hseen j hj).2.symm (huA_not j hj).2.symm (huB_not j hj).2.symm⟩
    have hτ_same (hs : (slotOf hn ωA.1 v).2 = (slotOf hn ωB.1 v).2) : τ v = v ∧ τ uA = uB := by
      rw [show τ = Equiv.swap uA uB from by simp only [τ, hs, ↓reduceIte]]
      exact ⟨Equiv.swap_apply_of_ne_of_ne huA_ne.symm huB_ne.symm, Equiv.swap_apply_left uA uB⟩
    have hτ_diff (hd : (slotOf hn ωA.1 v).2 ≠ (slotOf hn ωB.1 v).2) : τ v = uB ∧ τ uA = v := by
      rw [show τ = Equiv.swap v uB * Equiv.swap uA uB from by simp only [τ, hd, ↓reduceIte],
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne huA_ne.symm huB_ne.symm, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨rfl, rfl⟩
    have hτ_pair : (τ (orderedPairAt hn ωA.1 v).1, τ (orderedPairAt hn ωA.1 v).2) =
        orderedPairAt hn ωB.1 v := by
      rcases orderedPairAt_cases hn ωA.1 v with ⟨hA, hopA⟩ | ⟨hA, hopA⟩ <;>
        rcases orderedPairAt_cases hn ωB.1 v with ⟨hB, hopB⟩ | ⟨hB, hopB⟩ <;>
        rw [hopA, hopB]
      · obtain ⟨h1, h2⟩ := hτ_same (hA.trans hB.symm); exact Prod.ext h1 h2
      · obtain ⟨h1, h2⟩ := hτ_diff (by rw [hA, hB]; decide); exact Prod.ext h1 h2
      · obtain ⟨h1, h2⟩ := hτ_diff (by rw [hA, hB]; decide); exact Prod.ext h2 h1
      · obtain ⟨h1, h2⟩ := hτ_same (hA.trans hB.symm); exact Prod.ext h2 h1
    have hτ_inv_fix (j : Fin w₀.1) (hj : j.1 < i) :
        τ⁻¹ (orderedPairAt hn ωB.1 (vertIdx w₀ j)).1 =
          (orderedPairAt hn ωB.1 (vertIdx w₀ j)).1 ∧
        τ⁻¹ (orderedPairAt hn ωB.1 (vertIdx w₀ j)).2 =
          (orderedPairAt hn ωB.1 (vertIdx w₀ j)).2 := by
      rw [← hord_pre j hj]
      exact ⟨τ.symm_apply_eq.mpr (hτ_fix j hj).1.symm, τ.symm_apply_eq.mpr (hτ_fix j hj).2.symm⟩
    have hτ_inv_pair : (τ⁻¹ (orderedPairAt hn ωB.1 v).1, τ⁻¹ (orderedPairAt hn ωB.1 v).2) =
        orderedPairAt hn ωA.1 v := by rw [← hτ_pair]; ext <;> simp
    have hτ_bij := fun σ (hσ : σ ∈ permFiber hn w₀ (i + 1) ωA) ↦
      permFiber_succ_map hn w₀ hi ωA ωB hord_pre τ hτ_fix hτ_pair hσ
    have hτ_inv_bij := fun σ' (hσ' : σ' ∈ permFiber hn w₀ (i + 1) ωB) ↦
      (permFiber_succ_map hn w₀ hi ωB ωA (fun j hj ↦ (hord_pre j hj).symm)
        τ⁻¹ hτ_inv_fix hτ_inv_pair hσ').1
    have hperm_sum :
        ∑ σ' ∈ permFiber hn w₀ (i + 1) ωB, unrevealedExpected hn K w₀ (i + 1) σ' =
        ∑ σ ∈ permFiber hn w₀ (i + 1) ωA, unrevealedExpected hn K w₀ (i + 1) (τ * σ) :=
      (Finset.sum_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ (hτ_bij σ hσ).1)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun σ' hσ' ↦ ⟨τ⁻¹ * σ', hτ_inv_bij σ' hσ', by simp⟩) (fun _ _ ↦ rfl)).symm
    have hcard_eq : (permFiber hn w₀ (i + 1) ωB).card = (permFiber hn w₀ (i + 1) ωA).card :=
      (Finset.card_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ (hτ_bij σ hσ).1)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun σ' hσ' ↦ ⟨τ⁻¹ * σ', hτ_inv_bij σ' hσ', by simp⟩)).symm
    have hunrev_diff (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ permFiber hn w₀ (i + 1) ωA) :
        |unrevealedExpected hn K w₀ (i + 1) (τ * σ) -
          unrevealedExpected hn K w₀ (i + 1) σ| ≤ 2 :=
      unrevealedExpected_switch_abs_le_two hn hK w₀ hi ωA τ uB hτ_supp hσ (hτ_bij σ hσ).2
    have hrec_diff : |revealedWeight hn w₀ (i + 1) ωA - revealedWeight hn w₀ (i + 1) ωB| ≤ 2 := by
      have hnotA := pairStepRecord_notMem_revealedRecords hn w₀ hseen
      have hnotB := pairStepRecord_notMem_revealedRecords hn w₀ (ω := ωB) fun j hj ↦ by
        rw [← hord_pre j hj]; exact hseen j hj
      have hrec_eq : revealedRecords hn w₀ i ωA = revealedRecords hn w₀ i ωB := by
        ext r
        simp only [mem_revealedRecords_iff]
        constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
        · simpa only [revealPrefix_apply, hj, ↓reduceIte, Option.some.injEq] using
            (congrFun hpref j).symm
        · simpa only [revealPrefix_apply, hj, ↓reduceIte, Option.some.injEq] using congrFun hpref j
      rw [revealedWeight_def, revealedWeight_def, revealedRecords_succ hn w₀ hi ωA,
        revealedRecords_succ hn w₀ hi ωB, Finset.sum_insert hnotA, Finset.sum_insert hnotB,
        hrec_eq, add_sub_add_right_eq_sub, abs_le]
      have h2 (p : Bool × Bool) : (0 : ℝ) ≤ (twoBitWeight p : ℝ) ∧ (twoBitWeight p : ℝ) ≤ 2 :=
        ⟨Nat.cast_nonneg _, by rcases p with ⟨_ | _, _ | _⟩ <;> norm_num⟩
      constructor <;> linarith [h2 (pairStepRecord hn ωA v).2, h2 (pairStepRecord hn ωB v).2]
    rw [condExp_fiber_formula hn hK w₀ (i + 1) hωA,
      condExp_fiber_formula hn hK w₀ (i + 1) hωB, hperm_sum, hcard_eq]
    have hcard_pos : (0 : ℝ) < ((permFiber hn w₀ (i + 1) ωA).card : ℝ) := by
      rw [Nat.cast_pos, Finset.card_pos]
      exact ⟨ωA.1, (mem_permFiber_iff hn w₀ (i + 1) ωA ωA.1).mpr fun _ _ ↦ rfl⟩
    have havg_diff :
        |(∑ σ ∈ permFiber hn w₀ (i + 1) ωA, unrevealedExpected hn K w₀ (i + 1) σ) /
            ((permFiber hn w₀ (i + 1) ωA).card : ℝ) -
          (∑ σ ∈ permFiber hn w₀ (i + 1) ωA, unrevealedExpected hn K w₀ (i + 1) (τ * σ)) /
            ((permFiber hn w₀ (i + 1) ωA).card : ℝ)| ≤ 2 := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun σ hσ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      rw [abs_sub_comm]; exact hunrev_diff σ hσ
    rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (by linarith [hrec_diff, havg_diff])

private lemma weightChainMarkovKernel_tail_aux {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((weightChainMarkovKernel hn hK w₀).real
        {ℓ | lam ≤ (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1} ≤
      Real.exp (-lam ^ 2 / (32 * (w₀.1 : ℝ)))) ∧
    ((weightChainMarkovKernel hn hK w₀).real
        {ℓ | (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1 ≤ -lam} ≤
      Real.exp (-lam ^ 2 / (32 * (w₀.1 : ℝ)))) := by
  let μ := (oneStepPMF hK w₀).toMeasure
  let ℱ := revealFiltration hn w₀
  let Y : ℕ → StepOutcome n → ℝ := fun i ↦ μ[nextWeightReal | ℱ i]
  have hY : Martingale Y ℱ μ := martingale_condExp nextWeightReal ℱ μ
  have hY0 : Y 0 = fun _ ↦ oneStepExpectedWeight n K w₀.1 := by
    dsimp [Y]
    rw [show ℱ 0 = ⊥ from revealFiltration_zero hn w₀, condExp_bot,
      integral_nextWeightReal hn hK w₀]
  have hYw : Y w₀.1 =ᵐ[μ] nextWeightReal := condExp_end_ae_eq_nextWeightReal hn hK w₀
  have hbound : ∀ k < w₀.1, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ (4 : ℝ) := by
    intro k hk
    filter_upwards [ae_mem_support_pmf (oneStepPMF hK w₀),
      hY.condExp_ae_eq (Nat.le_succ k)] with ω hω hωm
    let fibFin : Finset (StepOutcome n) :=
      Finset.univ.filter fun ω' ↦ revealPrefix hn w₀ k ω' = revealPrefix hn w₀ k ω
    have hfib_meas : MeasurableSet[ℱ k] (fibFin : Set (StepOutcome n)) :=
      measurableSet_revealFiltration_fiber hn w₀ k ω
    have hce_int := setIntegral_condExp (ℱ.le k) (hY.integrable (k + 1)) hfib_meas
    have hconst : ∫ ω' in (fibFin : Set (StepOutcome n)), μ[Y (k + 1) | ℱ k] ω' ∂μ =
        μ.real (fibFin : Set (StepOutcome n)) * Y k ω := by
      have heq : Set.EqOn (μ[Y (k + 1) | ℱ k]) (fun _ ↦ μ[Y (k + 1) | ℱ k] ω)
          (fibFin : Set (StepOutcome n)) :=
        fun ω' hω' ↦ eq_of_stronglyMeasurable_revealFiltration hn w₀ k stronglyMeasurable_condExp
          (Finset.mem_filter.mp hω').2
      rw [setIntegral_congr_fun (ℱ.le k _ hfib_meas) heq, setIntegral_const, smul_eq_mul, ← hωm]
    have hmeas_sum : μ.real (fibFin : Set (StepOutcome n)) =
        ∑ ω' ∈ fibFin, (oneStepPMF hK w₀ ω').toReal := by
      have h1 := setIntegral_const (μ := μ) (s := (fibFin : Set (StepOutcome n))) (1 : ℝ)
      rw [smul_eq_mul, mul_one, setIntegral_pmf] at h1
      simpa only [mul_one] using h1.symm
    have hmeas_pos : 0 < μ.real (fibFin : Set (StepOutcome n)) := by
      rw [hmeas_sum]
      refine Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg)
        ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      rw [oneStepPMF_toReal]
      exact mul_pos (by positivity)
        (Finset.prod_pos fun j _ ↦ (mem_support_oneStepPMF_iff hK w₀ ω).mp hω j)
    have havg : |μ.real (fibFin : Set (StepOutcome n)) * Y (k + 1) ω -
        μ.real (fibFin : Set (StepOutcome n)) * Y k ω| ≤
        μ.real (fibFin : Set (StepOutcome n)) * 4 := by
      have h1 := setIntegral_const (μ := μ) (s := (fibFin : Set (StepOutcome n))) (Y (k + 1) ω)
      rw [smul_eq_mul, setIntegral_pmf] at h1
      have h2 := hconst.symm.trans hce_int; rw [setIntegral_pmf] at h2
      rw [← h1, h2, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun ω' _ ↦
        (mul_sub (oneStepPMF hK w₀ ω').toReal (Y (k + 1) ω) (Y (k + 1) ω')).symm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun ω' hω' ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hmeas_sum])
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hsupp' : ω' ∈ (oneStepPMF hK w₀).support
      · exact mul_le_mul_of_nonneg_left (condExp_fiber_diff_le_four hn hK w₀ hk hω hsupp'
          ((Finset.mem_filter.mp hω').2).symm) ENNReal.toReal_nonneg
      · rw [PMF.mem_support_iff, not_ne_iff] at hsupp'
        rw [hsupp', ENNReal.toReal_zero, zero_mul, zero_mul]
    rwa [← mul_sub, abs_mul, abs_of_pos hmeas_pos, mul_le_mul_iff_right₀ hmeas_pos] at havg
  have hsum4 : 2 * ∑ _k ∈ Finset.range w₀.1, (4 : ℝ) ^ 2 = 32 * (w₀.1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hup_Y := martingale_azuma_hoeffding_upper hY w₀.1 hbound hlam
  have hlo_Y := martingale_azuma_hoeffding_lower hY w₀.1 hbound hlam
  rw [hsum4] at hup_Y hlo_Y
  have hmap_eq (s : Set (Fin (n + 1))) :
      (weightChainMarkovKernel hn hK w₀).real s = μ.real (nextWeightFin ⁻¹' s) := by
    rw [← map_nextWeightFin_oneStepPMF hn hK w₀,
      Measure.real_def, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      Measure.real_def]
  constructor
  · have hset_ae : (nextWeightFin ⁻¹' {ℓ | lam ≤ (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1})
        =ᵐ[μ] {ω | lam ≤ Y w₀.1 ω - Y 0 ω} := by
      filter_upwards [hYw] with ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hY0, nextWeightFin_val,
        ← nextWeightReal_def] at *
      rw [hω]
    rw [hmap_eq, measureReal_congr hset_ae]; exact hup_Y
  · have hset_ae : (nextWeightFin ⁻¹' {ℓ | (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1 ≤ -lam})
        =ᵐ[μ] {ω | Y w₀.1 ω - Y 0 ω ≤ -lam} := by
      filter_upwards [hYw] with ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hY0, nextWeightFin_val,
        ← nextWeightReal_def] at *
      rw [hω]
    rw [hmap_eq, measureReal_congr hset_ae]; exact hlo_Y

end MeasureSection

/-- **Lemma 3.6 (Upper tail for one-step weight)**: for even
$n$, a reversible two-bit kernel $K$, $w_0 \in \{0, \dots, n\}$, and $\lambda \ge 0$,
$\Pr[X_{t+1} - \mathbb{E}[X_{t+1} \mid X_t = w_0] \ge \lambda \mid X_t = w_0] \le
\exp(-\lambda^2 / (32 w_0))$. -/
theorem weightChainMarkovKernel_upper_tail {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (weightChainMarkovKernel hn hK w₀).real
        {ℓ | lam ≤ (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1} ≤
      Real.exp (-lam ^ 2 / (32 * (w₀.1 : ℝ))) :=
  (weightChainMarkovKernel_tail_aux hn hK w₀ hlam).1

/-- **Lemma 3.6 (Lower tail for one-step weight)**: for even
$n$, a reversible two-bit kernel $K$, $w_0 \in \{0, \dots, n\}$, and $\lambda \ge 0$,
$\Pr[X_{t+1} - \mathbb{E}[X_{t+1} \mid X_t = w_0] \le -\lambda \mid X_t = w_0] \le
\exp(-\lambda^2 / (32 w_0))$. -/
theorem weightChainMarkovKernel_lower_tail {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (weightChainMarkovKernel hn hK w₀).real
        {ℓ | (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1 ≤ -lam} ≤
      Real.exp (-lam ^ 2 / (32 * (w₀.1 : ℝ))) :=
  (weightChainMarkovKernel_tail_aux hn hK w₀ hlam).2

/-- Strict upper-tail variant of `weightChainMarkovKernel_upper_tail`. -/
theorem weightChainMarkovKernel_upper_tail_lt {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (weightChainMarkovKernel hn hK w₀).real
        {ℓ | lam < (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1} ≤
      Real.exp (-lam ^ 2 / (32 * (w₀.1 : ℝ))) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
    (weightChainMarkovKernel_upper_tail hn hK w₀ hlam)

/-- Strict lower-tail variant of `weightChainMarkovKernel_lower_tail`. -/
theorem weightChainMarkovKernel_lower_tail_lt {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (weightChainMarkovKernel hn hK w₀).real
        {ℓ | (ℓ.1 : ℝ) - oneStepExpectedWeight n K w₀.1 < -lam} ≤
      Real.exp (-lam ^ 2 / (32 * (w₀.1 : ℝ))) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
    (weightChainMarkovKernel_lower_tail hn hK w₀ hlam)

end Papers.arxiv_2608_18536
