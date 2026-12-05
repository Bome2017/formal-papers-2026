module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_00693.FlattenPreimageCount

import Mathlib.Data.Fintype.Perm

/-!
# Run Restrictions and Gluing Construction for Parking Outcomes

This module begins the second half of Section 2 (`arXiv:2603.00693v1`, L713–L860): defining the
outcome preimage `Papers.arxiv_2603_00693.fubiniOutcomePreimage`, the run restriction map
`Papers.arxiv_2603_00693.runRestriction` and finset `Papers.arxiv_2603_00693.runRestrictionSet`,
the run coordinate decomposition `Papers.arxiv_2603_00693.runEquiv`, monotonicity and rank-offset
properties along runs, and the gluing construction `Papers.arxiv_2603_00693.glueRuns` sending
tuples of per-run monotone Fubini rankings back into `fubiniOutcomePreimage π` while preserving
tie multiplicities (`Papers.arxiv_2603_00693.prefCount_glueRuns_le_iff`).

## Main declarations

- `Papers.arxiv_2603_00693.fubiniOutcomePreimage`,
  `Papers.arxiv_2603_00693.mem_fubiniOutcomePreimage`: Fubini rankings of length `n` with fixed
  parking outcome `π`.
- `Papers.arxiv_2603_00693.runRestriction`, `Papers.arxiv_2603_00693.runRestrictionSet`:
  restriction `α|_τ` to the `r`-th run of `π` and finset `FR_τ` (`Definition 2.2`).
- `Papers.arxiv_2603_00693.runEquiv`, `Papers.arxiv_2603_00693.lt_of_runSlice_lt`,
  `Papers.arxiv_2603_00693.monotone_runRestriction`,
  `Papers.arxiv_2603_00693.runRestriction_zero_eq_sizeUpTo`,
  `Papers.arxiv_2603_00693.runRestriction_lt_sizeUpTo_add`: run-coordinate equivalence and order
  structure within and across runs.
- `Papers.arxiv_2603_00693.glueRuns`, `Papers.arxiv_2603_00693.isFubiniRanking_glueRuns`,
  `Papers.arxiv_2603_00693.parkingOutcome_glueRuns`,
  `Papers.arxiv_2603_00693.prefCount_glueRuns_le_iff`: gluing construction reconstructing
  `α ∈ O⁻¹(π)` from per-run monotone rankings.

## Source correspondence

- `Final.tex` (Section 2, `arXiv:2603.00693v1`):
  - Definition 2.2: `runRestriction`, `runRestrictionSet`.
  - Gluing & multiplicity preservation for Lemma 2.10 and Theorem 4.1–4.2:
    `glueRuns`, `isFubiniRanking_glueRuns`, `parkingOutcome_glueRuns`, `prefCount_glueRuns_le_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Outcome preimages and run restrictions (Definition 2.2) -/

/-- The finset of Fubini rankings `α : Fin n → Fin n` whose parking outcome is
`π : Equiv.Perm (Fin n)`. -/
noncomputable def fubiniOutcomePreimage {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Fin n → Fin n) := by
  classical
  exact Finset.univ.filter fun α ↦
    ∃ hα : IsFubiniRanking α,
      parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π

/-- Membership characterization for `fubiniOutcomePreimage`. -/
@[simp, grind =]
theorem mem_fubiniOutcomePreimage {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ fubiniOutcomePreimage π ↔
      ∃ hα : IsFubiniRanking α,
        parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π := by
  classical
  simp [fubiniOutcomePreimage]

/-- Every element of `fubiniOutcomePreimage π` belongs to `fubiniRankings n`. -/
theorem fubiniOutcomePreimage_subset_fubiniRankings {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fubiniOutcomePreimage π ⊆ fubiniRankings n := by
  intro α hα
  exact mem_fubiniRankings.mpr (mem_fubiniOutcomePreimage.mp hα).1

/-- Restriction `α|_τ` of a ranking `α : Fin n → Fin n` to the competitors appearing in the
`r`-th maximal increasing run of `π`. -/
def runRestriction {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin (runComposition π).length)
    (α : Fin n → Fin n) : Fin ((runComposition π).blocksFun r) → Fin n :=
  fun j ↦ α (runSlice π r j)

/-- Definitional unfolding of `runRestriction`. -/
theorem runRestriction_def {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin (runComposition π).length)
    (α : Fin n → Fin n) :
    runRestriction π r α = fun j ↦ α (runSlice π r j) :=
  rfl

/-- Entrywise evaluation of `runRestriction`. -/
@[simp, grind =]
theorem runRestriction_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin (runComposition π).length)
    (α : Fin n → Fin n) (j : Fin ((runComposition π).blocksFun r)) :
    runRestriction π r α j = α (runSlice π r j) :=
  rfl

/-- The finset `FR_τ` of all restrictions `runRestriction π r α` as `α` ranges over Fubini
rankings with parking outcome `π`. -/
noncomputable def runRestrictionSet {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) :
    Finset (Fin ((runComposition π).blocksFun r) → Fin n) :=
  (fubiniOutcomePreimage π).image (runRestriction π r)

/-- Definitional unfolding of `runRestrictionSet`. -/
theorem runRestrictionSet_def {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) :
    runRestrictionSet π r = (fubiniOutcomePreimage π).image (runRestriction π r) :=
  rfl

/-- Membership characterization for `runRestrictionSet`. -/
@[simp, grind =]
theorem mem_runRestrictionSet {n : ℕ} {π : Equiv.Perm (Fin n)}
    {r : Fin (runComposition π).length} {β : Fin ((runComposition π).blocksFun r) → Fin n} :
    β ∈ runRestrictionSet π r ↔
      ∃ α ∈ fubiniOutcomePreimage π, runRestriction π r α = β := by
  simp [runRestrictionSet_def]

/-! ### Run coordinate decomposition and structural bounds -/

/-- Equivalence between pairs `(r, j)` indexing the `j`-th competitor in the `r`-th run of `π`
and the competitor set `Fin n`. -/
def runEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (r : Fin (runComposition π).length) × Fin ((runComposition π).blocksFun r) ≃ Fin n :=
  (runComposition π).blocksFinEquiv.trans π

/-- Evaluation of `runEquiv`: `runEquiv π ⟨r, j⟩ = runSlice π r j`. -/
@[simp, grind =]
theorem runEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : (r : Fin (runComposition π).length) × Fin ((runComposition π).blocksFun r)) :
    runEquiv π p = runSlice π p.1 p.2 :=
  rfl

/-- Reconstructs competitor `c` from its `runEquiv` run-and-offset coordinates. -/
theorem eq_runSlice_symm {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin n) :
    c = runSlice π ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 := by
  change c = runEquiv π ((runEquiv π).symm c)
  exact ((runEquiv π).apply_symm_apply c).symm

/-- Evaluates `runSlice` at the `runEquiv` inverse coordinates of `c`. -/
theorem runSlice_symm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin n) :
    runSlice π ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 = c :=
  (eq_runSlice_symm π c).symm

/-- Inverse of `runEquiv π` evaluated on `runSlice π r j`. -/
theorem symm_runSlice {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (j : Fin ((runComposition π).blocksFun r)) :
    (runEquiv π).symm (runSlice π r j) = ⟨r, j⟩ := by
  change (runEquiv π).symm (runEquiv π ⟨r, j⟩) = ⟨r, j⟩
  exact (runEquiv π).symm_apply_apply ⟨r, j⟩

/-- Parking spot of `runSlice π r j` under outcome `π` in terms of `Composition.sizeUpTo`. -/
theorem spot_runSlice {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (j : Fin ((runComposition π).blocksFun r)) :
    (π⁻¹ (runSlice π r j) : ℕ) = (runComposition π).sizeUpTo r.1 + j.1 := by
  rw [runSlice_apply]
  change (π.symm (π ((runComposition π).embedding r j)) : ℕ) = _
  rw [π.symm_apply_apply]
  simp [Composition.coe_embedding]

private lemma sum_filter_lt_blocksFun {n : ℕ} (c : Composition n) (r : Fin c.length) :
    ∑ r' ∈ Finset.univ.filter (· < r), c.blocksFun r' = c.sizeUpTo r.1 := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ c.length),
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin c.length ↦ r'.1 < m), c.blocksFun r' =
        c.sizeUpTo m by
    have hfilt : (Finset.univ.filter fun r' : Fin c.length ↦ r' < r) =
        Finset.univ.filter fun r' : Fin c.length ↦ r'.1 < r.1 := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hfilt]
    exact h r.1 r.isLt.le
  intro m
  induction m with
  | zero =>
    intro _
    have hemp : (Finset.univ.filter fun r' : Fin c.length ↦ r'.1 < 0) = ∅ := by
      ext r'
      simp
    rw [hemp, Finset.sum_empty, c.sizeUpTo_zero]
  | succ m ih =>
    intro hm
    have hm_lt : m < c.length := hm
    let rₘ : Fin c.length := ⟨m, hm_lt⟩
    have hfilt : (Finset.univ.filter fun r' : Fin c.length ↦ r'.1 < m + 1) =
        insert rₘ (Finset.univ.filter fun r' : Fin c.length ↦ r'.1 < m) := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rₘ]
      omega
    have hnmem : rₘ ∉ Finset.univ.filter (fun r' : Fin c.length ↦ r'.1 < m) := by
      simp [rₘ]
    rw [hfilt, Finset.sum_insert hnmem, ih hm_lt.le, c.sizeUpTo_succ hm_lt, add_comm]
    rfl

/-- Number of competitors appearing in runs strictly preceding run `r` of `π`. -/
theorem card_filter_runEquiv_fst_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) :
    (Finset.univ.filter fun c : Fin n ↦ ((runEquiv π).symm c).1 < r).card =
      (runComposition π).sizeUpTo r.1 := by
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : Fin n ↦ ((runEquiv π).symm c).1 < r),
      ((runEquiv π).symm c).1 ∈ Finset.univ.filter (· < r) := fun c hc ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum :
      ∑ r' ∈ Finset.univ.filter (· < r),
          ((Finset.univ.filter fun c : Fin n ↦ ((runEquiv π).symm c).1 < r).filter
            fun c ↦ ((runEquiv π).symm c).1 = r').card =
        ∑ r' ∈ Finset.univ.filter (· < r), (runComposition π).blocksFun r' := by
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    have hr'_lt : r' < r := (Finset.mem_filter.mp hr').2
    rw [← Fintype.card_fin ((runComposition π).blocksFun r'),
      ← Finset.card_univ (α := Fin ((runComposition π).blocksFun r'))]
    refine Finset.card_bij
      (fun c hc ↦ (Finset.mem_filter.mp hc).2 ▸ ((runEquiv π).symm c).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ by
        apply (runEquiv π).symm.injective
        refine Sigma.ext ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm)
          ?_
        have aux : ∀ {a b : Fin (runComposition π).length} (ha : a = r') (hb : b = r')
            {ja : Fin ((runComposition π).blocksFun a)}
            {jb : Fin ((runComposition π).blocksFun b)},
            (ha ▸ ja : Fin ((runComposition π).blocksFun r')) = (hb ▸ jb) → HEq ja jb := by
          rintro a b rfl rfl ja jb h
          exact heq_of_eq h
        exact aux (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2 heq)
      (fun j _ ↦ ⟨runSlice π r' j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [symm_runSlice]; exact hr'_lt⟩, by rw [symm_runSlice]⟩, by
        have hsymm : (runEquiv π).symm (runSlice π r' j) = ⟨r', j⟩ := symm_runSlice π r' j
        have aux : ∀ {a : Fin (runComposition π).length}
            {ja : Fin ((runComposition π).blocksFun a)}
            (heq : (⟨a, ja⟩ : Σ x, Fin ((runComposition π).blocksFun x)) = ⟨r', j⟩)
            (hfst : a = r'), hfst ▸ ja = j := by
          rintro a ja heq rfl
          exact eq_of_heq (Sigma.ext_iff.mp heq).2
        exact aux hsymm (congrArg Sigma.fst hsymm)⟩)
  rw [hsum, sum_filter_lt_blocksFun]

/-- Competitors in earlier runs strictly precede competitors in later runs in rank whenever
`α ∈ fubiniOutcomePreimage π`. -/
theorem lt_of_runSlice_lt {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ fubiniOutcomePreimage π)
    {r₁ r₂ : Fin (runComposition π).length} (hr : r₁ < r₂)
    (j₁ : Fin ((runComposition π).blocksFun r₁))
    (j₂ : Fin ((runComposition π).blocksFun r₂)) :
    α (runSlice π r₁ j₁) < α (runSlice π r₂ j₂) := by
  obtain ⟨hFub, hout⟩ := mem_fubiniOutcomePreimage.mp hα
  rcases lt_trichotomy (α (runSlice π r₁ j₁)) (α (runSlice π r₂ j₂)) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hneq : ∀ {π' : Equiv.Perm (Fin n)}, π' = π →
        (∀ {a b : Fin (runComposition π').length} (_ : a < b)
          (ja : Fin ((runComposition π').blocksFun a))
          (jb : Fin ((runComposition π').blocksFun b)),
          α (runSlice π' a ja) ≠ α (runSlice π' b jb)) →
        α (runSlice π r₁ j₁) ≠ α (runSlice π r₂ j₂) := by
      rintro π' rfl h
      exact h hr j₁ j₂
    exact hneq hout (fun hab ja jb ↦ ties_not_across_runs hFub hab ja jb) heq
  · exfalso
    have hspot := lt_rank_imp_spot_lt hFub hgt
    dsimp only at hspot
    rw [hout, Fin.lt_def, spot_runSlice π r₁ j₁, spot_runSlice π r₂ j₂] at hspot
    have h1 : (runComposition π).sizeUpTo r₁.1 + j₁.1 <
        (runComposition π).sizeUpTo (r₁.1 + 1) := by
      rw [(runComposition π).sizeUpTo_succ r₁.isLt]
      exact Nat.add_lt_add_left j₁.isLt _
    have h2 : (runComposition π).sizeUpTo (r₁.1 + 1) ≤ (runComposition π).sizeUpTo r₂.1 :=
      (runComposition π).monotone_sizeUpTo (Nat.succ_le_of_lt hr)
    omega

/-- Within a single run `r`, ranks of competitors in `α ∈ fubiniOutcomePreimage π` are weakly
increasing. -/
theorem monotone_runRestriction {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ fubiniOutcomePreimage π) (r : Fin (runComposition π).length) :
    Monotone (runRestriction π r α) := by
  obtain ⟨hFub, hout⟩ := mem_fubiniOutcomePreimage.mp hα
  intro j₁ j₂ hj
  by_contra hnot
  have hgt : α (runSlice π r j₂) < α (runSlice π r j₁) := lt_of_not_ge hnot
  have hspot := lt_rank_imp_spot_lt hFub hgt
  dsimp only at hspot
  rw [hout, Fin.lt_def, spot_runSlice π r j₂, spot_runSlice π r j₁] at hspot
  have hjle : j₁.1 ≤ j₂.1 := hj
  omega

/-- The first competitor of run `r` has 0-indexed rank equal to `(runComposition π).sizeUpTo r.1`
for every `α ∈ fubiniOutcomePreimage π`. -/
theorem runRestriction_zero_eq_sizeUpTo {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ fubiniOutcomePreimage π) (r : Fin (runComposition π).length) :
    (runRestriction π r α ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) =
      (runComposition π).sizeUpTo r.1 := by
  obtain ⟨hFub, _⟩ := mem_fubiniOutcomePreimage.mp hα
  let j₀ : Fin ((runComposition π).blocksFun r) := ⟨0, blocksFun_pos (runComposition π) r⟩
  have hchar := (isFubiniRanking_iff_eq_card_lt α).mp hFub (runSlice π r j₀)
  rw [runRestriction_apply, hchar]
  have hset : (Finset.univ.filter fun c : Fin n ↦ α c < α (runSlice π r j₀)) =
      Finset.univ.filter fun c : Fin n ↦ ((runEquiv π).symm c).1 < r := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hceq : c = runSlice π ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 :=
      eq_runSlice_symm π c
    constructor
    · intro hlt
      by_contra hnot
      rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hgt
      · have hle : α (runSlice π r j₀) ≤ α c := by
          rw [hceq]
          have hmono := monotone_runRestriction hα r
          have hj_le : j₀ ≤ ⟨((runEquiv π).symm c).2.1,
              by rw [heq]; exact ((runEquiv π).symm c).2.isLt⟩ :=
            Fin.le_def.mpr (Nat.zero_le _)
          have hstep := hmono hj_le
          dsimp only [runRestriction_apply] at hstep
          have aux : ∀ {a : Fin (runComposition π).length} (ha : a = r)
              (ja : Fin ((runComposition π).blocksFun a)),
              runSlice π r ⟨ja.1, ha ▸ ja.isLt⟩ = runSlice π a ja := by
            rintro a rfl ja; rfl
          rwa [← aux heq.symm ((runEquiv π).symm c).2]
        exact not_le_of_gt hlt hle
      · have hgt' : α (runSlice π r j₀) < α c := by
          rw [hceq]
          exact lt_of_runSlice_lt hα hgt j₀ ((runEquiv π).symm c).2
        exact not_lt_of_gt hgt' hlt
    · intro hr'
      rw [hceq]
      exact lt_of_runSlice_lt hα hr' ((runEquiv π).symm c).2 j₀
  rw [hset, card_filter_runEquiv_fst_lt]

/-- Every competitor in run `r` has 0-indexed rank strictly below
`(runComposition π).sizeUpTo r.1 + (runComposition π).blocksFun r`. -/
theorem runRestriction_lt_sizeUpTo_add {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ fubiniOutcomePreimage π) (r : Fin (runComposition π).length)
    (j : Fin ((runComposition π).blocksFun r)) :
    (runRestriction π r α j : ℕ) <
      (runComposition π).sizeUpTo r.1 + (runComposition π).blocksFun r := by
  obtain ⟨hFub, hout⟩ := mem_fubiniOutcomePreimage.mp hα
  have hpf := isParkingFunction_of_isFubiniRanking hFub
  have hle := le_parkingSpot α hpf (runSlice π r j)
  rw [← parkingOutcome_symm_apply α hpf, hout, Fin.le_def, spot_runSlice π r j] at hle
  have hj_lt := j.isLt
  rw [runRestriction_apply]
  omega

/-! ### Gluing per-run monotone rankings into `O⁻¹(π)` -/

/-- Gluing a family
`β r : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r)`
of per-run rankings into a single length-`n` preference vector along the runs of `π`. -/
def glueRuns {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r)) :
    Fin n → Fin n :=
  fun c ↦
    let p := (runEquiv π).symm c
    ⟨(runComposition π).sizeUpTo p.1.1 + (β p.1 p.2 : ℕ), by
      have hlt : (β p.1 p.2 : ℕ) < (runComposition π).blocksFun p.1 := (β p.1 p.2).isLt
      have hsucc : (runComposition π).sizeUpTo p.1.1 + (runComposition π).blocksFun p.1 =
          (runComposition π).sizeUpTo (p.1.1 + 1) :=
        ((runComposition π).sizeUpTo_succ p.1.isLt).symm
      have hle : (runComposition π).sizeUpTo (p.1.1 + 1) ≤ n :=
        (runComposition π).sizeUpTo_le _
      omega⟩

/-- Definitional unfolding of `glueRuns`. -/
theorem glueRuns_def {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    (c : Fin n) :
    glueRuns π β c =
      ⟨(runComposition π).sizeUpTo ((runEquiv π).symm c).1.1 +
        (β ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 : ℕ), by
        have hlt := (β ((runEquiv π).symm c).1 ((runEquiv π).symm c).2).isLt
        have hsucc : (runComposition π).sizeUpTo ((runEquiv π).symm c).1.1 +
            (runComposition π).blocksFun ((runEquiv π).symm c).1 =
            (runComposition π).sizeUpTo (((runEquiv π).symm c).1.1 + 1) :=
          ((runComposition π).sizeUpTo_succ ((runEquiv π).symm c).1.isLt).symm
        have hle := (runComposition π).sizeUpTo_le (((runEquiv π).symm c).1.1 + 1)
        omega⟩ :=
  rfl

/-- Evaluating `glueRuns π β` on competitor `runSlice π r j` yields
`(runComposition π).sizeUpTo r.1 + (β r j : ℕ)`. -/
theorem glueRuns_runSlice {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    (r : Fin (runComposition π).length) (j : Fin ((runComposition π).blocksFun r)) :
    (glueRuns π β (runSlice π r j) : ℕ) = (runComposition π).sizeUpTo r.1 + (β r j : ℕ) := by
  rw [glueRuns_def]
  have hsymm : (runEquiv π).symm (runSlice π r j) = ⟨r, j⟩ := symm_runSlice π r j
  have aux : ∀ p : (r' : Fin (runComposition π).length) × Fin ((runComposition π).blocksFun r'),
      p = ⟨r, j⟩ → (runComposition π).sizeUpTo p.1.1 + (β p.1 p.2 : ℕ) =
        (runComposition π).sizeUpTo r.1 + (β r j : ℕ) := by
    rintro p rfl; rfl
  exact aux _ hsymm

private lemma glueRuns_lt_of_fst_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    {c₁ c₂ : Fin n} (h : ((runEquiv π).symm c₁).1 < ((runEquiv π).symm c₂).1) :
    glueRuns π β c₁ < glueRuns π β c₂ := by
  set p₁ := (runEquiv π).symm c₁
  set p₂ := (runEquiv π).symm c₂
  have hc₁ : c₁ = runSlice π p₁.1 p₁.2 := eq_runSlice_symm π c₁
  have hc₂ : c₂ = runSlice π p₂.1 p₂.2 := eq_runSlice_symm π c₂
  rw [hc₁, hc₂, Fin.lt_def, glueRuns_runSlice, glueRuns_runSlice]
  have h1 : (β p₁.1 p₁.2 : ℕ) < (runComposition π).blocksFun p₁.1 := (β p₁.1 p₁.2).isLt
  have h2 : (runComposition π).sizeUpTo p₁.1.1 + (runComposition π).blocksFun p₁.1 =
      (runComposition π).sizeUpTo (p₁.1.1 + 1) :=
    ((runComposition π).sizeUpTo_succ p₁.1.isLt).symm
  have h3 : (runComposition π).sizeUpTo (p₁.1.1 + 1) ≤ (runComposition π).sizeUpTo p₂.1.1 :=
    (runComposition π).monotone_sizeUpTo (Nat.succ_le_of_lt h)
  omega

/-- Gluing Fubini rankings along the runs of `π` produces a Fubini ranking of length `n`. -/
theorem isFubiniRanking_glueRuns {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    (hβ : ∀ r : Fin (runComposition π).length, IsFubiniRanking (β r)) :
    IsFubiniRanking (glueRuns π β) := by
  rw [isFubiniRanking_iff_eq_card_lt]
  intro c
  set r := ((runEquiv π).symm c).1
  set j := ((runEquiv π).symm c).2
  have hc_eq : c = runSlice π r j := eq_runSlice_symm π c
  rw [hc_eq, glueRuns_runSlice]
  let S₁ := Finset.univ.filter fun c' : Fin n ↦ ((runEquiv π).symm c').1 < r
  let S₂ := Finset.univ.filter fun c' : Fin n ↦
    ((runEquiv π).symm c').1 = r ∧ glueRuns π β c' < glueRuns π β (runSlice π r j)
  have hunion :
      (Finset.univ.filter fun c' : Fin n ↦
          glueRuns π β c' < glueRuns π β (runSlice π r j)) = S₁ ∪ S₂ := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂]
    constructor
    · intro hlt
      rcases lt_trichotomy ((runEquiv π).symm c').1 r with hr' | hr' | hr'
      · exact Or.inl hr'
      · exact Or.inr ⟨hr', hlt⟩
      · exfalso
        have hlt' := glueRuns_lt_of_fst_lt π β (c₁ := runSlice π r j) (c₂ := c') (by
          rw [symm_runSlice]; exact hr')
        exact not_lt_of_gt hlt' hlt
    · rintro (hr' | ⟨_, hlt⟩)
      · exact glueRuns_lt_of_fst_lt π β (c₁ := c') (c₂ := runSlice π r j) (by
          rw [symm_runSlice]; exact hr')
      · exact hlt
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro c' h1 h2
    exact (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS1 : S₁.card = (runComposition π).sizeUpTo r.1 := card_filter_runEquiv_fst_lt π r
  have hS2 : S₂.card = (β r j : ℕ) := by
    rw [(isFubiniRanking_iff_eq_card_lt (β r)).mp (hβ r) j]
    refine Finset.card_bij
      (fun c' hc' ↦ (Finset.mem_filter.mp hc').2.1 ▸ ((runEquiv π).symm c').2)
      (fun c' hc' ↦ by
        rcases Finset.mem_filter.mp hc' with ⟨_, hr', hlt⟩
        have hc'_eq : c' = runSlice π ((runEquiv π).symm c').1 ((runEquiv π).symm c').2 :=
          eq_runSlice_symm π c'
        have aux : ∀ {a : Fin (runComposition π).length} (ha : a = r)
            (ja : Fin ((runComposition π).blocksFun a)),
            glueRuns π β (runSlice π a ja) < glueRuns π β (runSlice π r j) →
            β r (ha ▸ ja) < β r j := by
          rintro a rfl ja h
          dsimp only
          rw [Fin.lt_def, glueRuns_runSlice, glueRuns_runSlice] at h
          exact Fin.lt_def.mpr (Nat.add_lt_add_iff_left.mp h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          aux hr' ((runEquiv π).symm c').2 (hc'_eq ▸ hlt)⟩)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ by
        apply (runEquiv π).symm.injective
        refine Sigma.ext ((Finset.mem_filter.mp hc₁).2.1.trans
          (Finset.mem_filter.mp hc₂).2.1.symm) ?_
        have aux : ∀ {a b : Fin (runComposition π).length} (ha : a = r) (hb : b = r)
            {ja : Fin ((runComposition π).blocksFun a)}
            {jb : Fin ((runComposition π).blocksFun b)},
            (ha ▸ ja : Fin ((runComposition π).blocksFun r)) = (hb ▸ jb) → HEq ja jb := by
          rintro a b rfl rfl ja jb h
          exact heq_of_eq h
        exact aux (Finset.mem_filter.mp hc₁).2.1 (Finset.mem_filter.mp hc₂).2.1 heq)
      (fun j' hj' ↦ ⟨runSlice π r j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [symm_runSlice]
        refine ⟨rfl, Fin.lt_def.mpr ?_⟩
        rw [glueRuns_runSlice, glueRuns_runSlice]
        exact Nat.add_lt_add_left (Fin.lt_def.mp (Finset.mem_filter.mp hj').2) _⟩, by
        have hsymm : (runEquiv π).symm (runSlice π r j') = ⟨r, j'⟩ := symm_runSlice π r j'
        have aux : ∀ {a : Fin (runComposition π).length}
            {ja : Fin ((runComposition π).blocksFun a)}
            (heq : (⟨a, ja⟩ : Σ x, Fin ((runComposition π).blocksFun x)) = ⟨r, j'⟩)
            (hfst : a = r), hfst ▸ ja = j' := by
          rintro a ja heq rfl
          exact eq_of_heq (Sigma.ext_iff.mp heq).2
        exact aux hsymm (congrArg Sigma.fst hsymm)⟩)
  rw [hS1, hS2]

/-- Gluing monotone Fubini rankings along the runs of `π` always produces a Fubini ranking whose
parking outcome is `π`. -/
theorem parkingOutcome_glueRuns {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    (hβ : ∀ r : Fin (runComposition π).length, IsFubiniRanking (β r) ∧ Monotone (β r)) :
    let α := glueRuns π β
    let hα := isFubiniRanking_glueRuns π β fun r ↦ (hβ r).1
    parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π := by
  intro α hα
  let hpf := isParkingFunction_of_isFubiniRanking hα
  have heq : parkingOutcome α hpf = (π⁻¹)⁻¹ := by
    refine parkingOutcome_eq_of_spec α hpf π⁻¹ ?_ ?_
    · intro c
      set p := (runEquiv π).symm c
      have hc : c = runSlice π p.1 p.2 := eq_runSlice_symm π c
      rw [hc, Fin.le_def, glueRuns_runSlice, spot_runSlice]
      have hpf_r := isParkingFunction_of_isFubiniRanking (hβ p.1).1
      have hsort := (isParkingFunction_iff_comp_sort_le (β p.1)).mp hpf_r
      have hrefl : Tuple.sort (β p.1) = Equiv.refl _ :=
        Tuple.sort_eq_refl_iff_monotone.mpr (hβ p.1).2
      have hle := hsort p.2
      simp only [hrefl, Equiv.coe_refl, id_eq] at hle
      exact Nat.add_le_add_left (Fin.le_def.mp hle) _
    · intro c c' hcc' hlt
      set p := (runEquiv π).symm c
      set p' := (runEquiv π).symm c'
      have hc : c = runSlice π p.1 p.2 := eq_runSlice_symm π c
      have hc' : c' = runSlice π p'.1 p'.2 := eq_runSlice_symm π c'
      rw [hc, hc'] at hcc' hlt ⊢
      rw [Fin.le_def, glueRuns_runSlice, spot_runSlice] at hcc'
      rw [Fin.lt_def, spot_runSlice, spot_runSlice] at hlt
      have hp_eq : p'.1 = p.1 := by
        rcases lt_trichotomy p'.1 p.1 with hlt_r | heq_r | hgt_r
        · exfalso
          have h1 : (runComposition π).sizeUpTo p'.1.1 + p'.2.1 <
              (runComposition π).sizeUpTo (p'.1.1 + 1) := by
            rw [(runComposition π).sizeUpTo_succ p'.1.isLt]
            exact Nat.add_lt_add_left p'.2.isLt _
          have h2 : (runComposition π).sizeUpTo (p'.1.1 + 1) ≤
              (runComposition π).sizeUpTo p.1.1 :=
            (runComposition π).monotone_sizeUpTo (Nat.succ_le_of_lt hlt_r)
          omega
        · exact heq_r
        · exfalso
          have h1 : (runComposition π).sizeUpTo p.1.1 + p.2.1 <
              (runComposition π).sizeUpTo (p.1.1 + 1) := by
            rw [(runComposition π).sizeUpTo_succ p.1.isLt]
            exact Nat.add_lt_add_left p.2.isLt _
          have h2 : (runComposition π).sizeUpTo (p.1.1 + 1) ≤
              (runComposition π).sizeUpTo p'.1.1 :=
            (runComposition π).monotone_sizeUpTo (Nat.succ_le_of_lt hgt_r)
          omega
      have hp_val : p'.1.1 = p.1.1 := congrArg Fin.val hp_eq
      rw [hp_val] at hlt
      have hj_lt : p'.2.1 < p.2.1 := Nat.add_lt_add_iff_left.mp hlt
      have aux : ∀ {a b : Fin (runComposition π).length}
          (ja : Fin ((runComposition π).blocksFun a)) (h : a = b),
          runSlice π a ja = runSlice π b ⟨ja.1, h ▸ ja.isLt⟩ := by
        rintro a b ja rfl; rfl
      rw [aux p'.2 hp_eq]
      exact runSlice_strictMono π p.1 (Fin.mk_lt_mk.mpr hj_lt)
  simpa using heq

/-- Preference multiplicities of `glueRuns π β` agree with those of each component `β r`. -/
theorem prefCount_glueRuns_runSlice {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    (r : Fin (runComposition π).length) (j : Fin ((runComposition π).blocksFun r)) :
    prefCount (glueRuns π β) (glueRuns π β (runSlice π r j)) = prefCount (β r) (β r j) := by
  rw [prefCount_def, prefCount_def]
  have hfst_eq : ∀ c : Fin n, glueRuns π β c = glueRuns π β (runSlice π r j) →
      ((runEquiv π).symm c).1 = r := by
    intro c hc_eq
    rcases lt_trichotomy ((runEquiv π).symm c).1 r with hlt | heq | hgt
    · exact absurd hc_eq
        (glueRuns_lt_of_fst_lt π β (c₁ := c) (c₂ := runSlice π r j) (by
          rw [symm_runSlice]; exact hlt)).ne
    · exact heq
    · exact absurd hc_eq.symm
        (glueRuns_lt_of_fst_lt π β (c₁ := runSlice π r j) (c₂ := c) (by
          rw [symm_runSlice]; exact hgt)).ne
  refine Finset.card_bij
    (fun c hc ↦ hfst_eq c (Finset.mem_filter.mp hc).2 ▸ ((runEquiv π).symm c).2)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 := (Finset.mem_filter.mp hc).2
      have hfst := hfst_eq c h1
      have hc_eq : c = runSlice π r (hfst ▸ ((runEquiv π).symm c).2) := by
        have hs := eq_runSlice_symm π c
        have haux : ∀ p : (r' : Fin (runComposition π).length) ×
            Fin ((runComposition π).blocksFun r'),
            (h : p.1 = r) → runSlice π p.1 p.2 = runSlice π r (h ▸ p.2) := by
          rintro ⟨r', j''⟩ rfl; rfl
        exact hs.trans (haux _ hfst)
      rw [hc_eq, Fin.ext_iff, glueRuns_runSlice, glueRuns_runSlice] at h1
      exact Fin.ext (by omega)⟩)
    (fun c₁ hc₁ c₂ hc₂ heq ↦ by
      apply (runEquiv π).symm.injective
      refine Sigma.ext ((hfst_eq c₁ (Finset.mem_filter.mp hc₁).2).trans
        (hfst_eq c₂ (Finset.mem_filter.mp hc₂).2).symm) ?_
      have haux : ∀ {a b : Fin (runComposition π).length} (ha : a = r) (hb : b = r)
          {ja : Fin ((runComposition π).blocksFun a)}
          {jb : Fin ((runComposition π).blocksFun b)},
          (ha ▸ ja : Fin ((runComposition π).blocksFun r)) = (hb ▸ jb) → HEq ja jb := by
        rintro a b rfl rfl ja jb h
        exact heq_of_eq h
      exact haux (hfst_eq c₁ (Finset.mem_filter.mp hc₁).2)
        (hfst_eq c₂ (Finset.mem_filter.mp hc₂).2) heq)
    (fun j' hj' ↦ ⟨runSlice π r j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.ext_iff, glueRuns_runSlice, glueRuns_runSlice,
        congrArg Fin.val (Finset.mem_filter.mp hj').2]⟩, by
      have hsymm : (runEquiv π).symm (runSlice π r j') = ⟨r, j'⟩ := symm_runSlice π r j'
      have aux : ∀ {r' : Fin (runComposition π).length}
          {j'' : Fin ((runComposition π).blocksFun r')}
          (heq : (⟨r', j''⟩ : Σ x, Fin ((runComposition π).blocksFun x)) = ⟨r, j'⟩)
          (hfst : r' = r), hfst ▸ j'' = j' := by
        rintro r' j'' heq rfl
        exact eq_of_heq (Sigma.ext_iff.mp heq).2
      exact aux hsymm (congrArg Sigma.fst hsymm)⟩)

/-- Bound on all preference multiplicities of `glueRuns π β` in terms of its per-run
components `β r`. -/
theorem prefCount_glueRuns_le_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (β : ∀ r : Fin (runComposition π).length,
      Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r))
    (m : ℕ) :
    (∀ v : Fin n, prefCount (glueRuns π β) v ≤ m) ↔
      ∀ (r : Fin (runComposition π).length) (w : Fin ((runComposition π).blocksFun r)),
        prefCount (β r) w ≤ m := by
  constructor
  · intro h r w
    by_cases hw : ∃ j : Fin ((runComposition π).blocksFun r), β r j = w
    · rcases hw with ⟨j, rfl⟩
      rw [← prefCount_glueRuns_runSlice π β r j]
      exact h _
    · have h0 : prefCount (β r) w = 0 := by
        rw [prefCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        exact fun heq ↦ hw ⟨j, heq⟩
      omega
  · intro h v
    by_cases hv : ∃ c : Fin n, glueRuns π β c = v
    · rcases hv with ⟨c, rfl⟩
      have hc : c = runSlice π ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 :=
        eq_runSlice_symm π c
      rw [hc, prefCount_glueRuns_runSlice]
      exact h _ _
    · have h0 : prefCount (glueRuns π β) v = 0 := by
        rw [prefCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _
        exact fun heq ↦ hv ⟨c, heq⟩
      omega

end Papers.arxiv_2603_00693
