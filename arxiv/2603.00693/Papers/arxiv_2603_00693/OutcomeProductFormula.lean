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

public import Papers.arxiv_2603_00693.OrderedPartitionChain
public import Papers.arxiv_2603_00693.RunRestrictions

import Mathlib.Data.Fintype.Perm

/-!
# Product Decomposition, `2 ^ (n - k)` Formula, and Eulerian Enumeration

This module completes Section 2 (`arXiv:2603.00693v1`, L720–L974): proving the shift bijection
between `runRestrictionSet π r` and monotone Fubini rankings
(`Papers.arxiv_2603_00693.runRestrictionEquivMonotone`), establishing the product bijection
`Papers.arxiv_2603_00693.fubiniOutcomeEquivRunRestrictions` and
`Papers.arxiv_2603_00693.fubiniOutcomeEquivMonotoneTuple`, proving
`|\mathcal{O}^{-1}_{\mathrm{FR}_n}(\pi)| = 2^{n - k}`
(`Papers.arxiv_2603_00693.card_fubiniOutcomePreimage`,
`Papers.arxiv_2603_00693.card_fubiniOutcomePreimage_eq_prod`), verifying the `π = 1324` and
`π = 36145278` examples, and proving the Eulerian formulas for `Nat.orderedBell n` (`Eq. 1–2`,
`Corollary 2.3`).

## Main declarations

- `Papers.arxiv_2603_00693.runRestrictionEquivMonotone`,
  `Papers.arxiv_2603_00693.card_runRestrictionSet`: bijection between `runRestrictionSet π r`
  and monotone Fubini rankings of length `(runComposition π).blocksFun r` (`Lemma 2.10`).
- `Papers.arxiv_2603_00693.fubiniOutcomeEquivMonotoneTuple`,
  `Papers.arxiv_2603_00693.fubiniOutcomeEquivRunRestrictions`,
  `Papers.arxiv_2603_00693.card_fubiniOutcomePreimage`,
  `Papers.arxiv_2603_00693.card_fubiniOutcomePreimage_eq_prod`: product decomposition and
  `2 ^ (n - runCount π)` count (`Corollary 2.2`, `Remark 2.4`).
- `Papers.arxiv_2603_00693.runRestriction_witness_1324`,
  `Papers.arxiv_2603_00693.runRestriction_witness_36145278`: Section 2 worked witnesses.
- `Papers.arxiv_2603_00693.orderedBell_eq_sum_card_fubiniOutcomePreimage`,
  `Papers.arxiv_2603_00693.orderedBell_eq_sum_two_pow_mul_eulerian`,
  `Papers.arxiv_2603_00693.orderedBell_eq_sum_eulerian_alt`: Eulerian formulas for
  `Nat.orderedBell n` (`Eq. 1–2`, `Corollary 2.3`).

## Source correspondence

- `Final.tex` (Section 1 & Section 2, `arXiv:2603.00693v1`):
  - Example (L721–L724): `runRestriction_witness_1324`.
  - Lemma 2.10: `runRestrictionEquivMonotone`, `card_runRestrictionSet`.
  - Remark:
    `fubiniOutcomeEquivRunRestrictions`, `card_fubiniOutcomePreimage_eq_prod`.
  - Example (L835–L921): `runRestriction_witness_36145278`.
  - Corollary 2.2: `card_fubiniOutcomePreimage`,
    `card_fubiniOutcomePreimage_eq_prod`.
  - Corollary 2.3 & Eq. (1)–(2) (L171–L173, L250–L255):
    `orderedBell_eq_sum_card_fubiniOutcomePreimage`, `orderedBell_eq_sum_two_pow_mul_eulerian`,
    `orderedBell_eq_sum_eulerian_alt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Lemma 2.10, product decomposition, and Corollary 2.2 -/

private lemma runRestriction_sub_zero_spec {n : ℕ} {π : Equiv.Perm (Fin n)}
    {r : Fin (runComposition π).length} {α : Fin n → Fin n}
    (hα : α ∈ fubiniOutcomePreimage π) :
    let hpos := blocksFun_pos (runComposition π) r
    let f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) :=
      fun j ↦ ⟨(runRestriction π r α j : ℕ) - (runRestriction π r α ⟨0, hpos⟩ : ℕ), by
        have h0 := runRestriction_zero_eq_sizeUpTo hα r
        have hlt := runRestriction_lt_sizeUpTo_add hα r j
        omega⟩
    IsFubiniRanking f ∧ Monotone f := by
  intro hpos f
  have h0 := runRestriction_zero_eq_sizeUpTo hα r
  have hmono_α := monotone_runRestriction hα r
  refine ⟨(isFubiniRanking_iff_eq_card_lt f).mpr fun j ↦ ?_, fun j₁ j₂ hj ↦
    Fin.le_def.mpr (Nat.sub_le_sub_right (Fin.le_def.mp (hmono_α hj)) _)⟩
  have hFub := (mem_fubiniOutcomePreimage.mp hα).1
  have hchar := (isFubiniRanking_iff_eq_card_lt α).mp hFub (runSlice π r j)
  have hsplit : (Finset.univ.filter fun c' : Fin n ↦ α c' < α (runSlice π r j)).card =
      (Finset.univ.filter fun c' : Fin n ↦ ((runEquiv π).symm c').1 < r).card +
        (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦ f j' < f j).card := by
    have hs₁ : (Finset.univ.filter fun c' : Fin n ↦ α c' < α (runSlice π r j)) =
        (Finset.univ.filter fun c' : Fin n ↦ ((runEquiv π).symm c').1 < r) ∪
          (Finset.univ.filter fun c' : Fin n ↦
            ((runEquiv π).symm c').1 = r ∧ α c' < α (runSlice π r j)) := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hc' : c' = runSlice π ((runEquiv π).symm c').1 ((runEquiv π).symm c').2 :=
        eq_runSlice_symm π c'
      set r' := ((runEquiv π).symm c').1
      set j' := ((runEquiv π).symm c').2
      constructor
      · intro hlt
        rcases lt_trichotomy r' r with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr ⟨h2, hlt⟩
        · exact absurd (lt_of_runSlice_lt hα h3 j j') (not_lt_of_gt (hc' ▸ hlt))
      · rintro (h1 | ⟨_, hlt⟩)
        · rw [hc']; exact lt_of_runSlice_lt hα h1 j' j
        · exact hlt
    have hdisj : Disjoint
        (Finset.univ.filter fun c' : Fin n ↦ ((runEquiv π).symm c').1 < r)
        (Finset.univ.filter fun c' : Fin n ↦
          ((runEquiv π).symm c').1 = r ∧ α c' < α (runSlice π r j)) := by
      rw [Finset.disjoint_left]
      intro c' h1 h2
      exact (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2.1
    rw [hs₁, Finset.card_union_of_disjoint hdisj]
    congr 1
    refine Finset.card_bij
      (fun c' hc' ↦ (Finset.mem_filter.mp hc').2.1 ▸ ((runEquiv π).symm c').2)
      (fun c' hc' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hr' : ((runEquiv π).symm c').1 = r := (Finset.mem_filter.mp hc').2.1
        have hlt : α c' < α (runSlice π r j) := (Finset.mem_filter.mp hc').2.2
        have hval_eq : runSlice π r ((Finset.mem_filter.mp hc').2.1 ▸ ((runEquiv π).symm c').2) =
            c' := by
          have aux : ∀ (p : (r' : Fin (runComposition π).length) ×
              Fin ((runComposition π).blocksFun r')) (hp : p.1 = r),
              runSlice π r (hp ▸ p.2) = runSlice π p.1 p.2 := by
            rintro ⟨r', j'⟩ rfl; rfl
          rw [aux ((runEquiv π).symm c') hr', runSlice_symm_eq π c']
        have h0' : (α (runSlice π r ⟨0, hpos⟩) : ℕ) = (runComposition π).sizeUpTo r.1 := by
          simpa [runRestriction_apply] using h0
        have h0_le_j' : (runComposition π).sizeUpTo r.1 ≤ (α c' : ℕ) := by
          rw [← h0', ← hval_eq]
          exact Fin.le_def.mpr (hmono_α (Fin.le_def.mpr (Nat.zero_le _)))
        have h0_le_j : (runComposition π).sizeUpTo r.1 ≤ (α (runSlice π r j) : ℕ) := by
          rw [← h0']
          exact Fin.le_def.mpr (hmono_α (Fin.le_def.mpr (Nat.zero_le _)))
        rw [Fin.lt_def] at hlt ⊢
        dsimp only [f, runRestriction_apply]
        rw [hval_eq]
        omega⟩)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ by
        apply (runEquiv π).symm.injective
        refine Sigma.ext ((Finset.mem_filter.mp hc₁).2.1.trans
          (Finset.mem_filter.mp hc₂).2.1.symm) ?_
        have aux : ∀ {a b : Fin (runComposition π).length} (ha : a = r) (hb : b = r)
            {ja : Fin ((runComposition π).blocksFun a)}
            {jb : Fin ((runComposition π).blocksFun b)},
            (ha ▸ ja : Fin ((runComposition π).blocksFun r)) = (hb ▸ jb) → HEq ja jb := by
          rintro a b rfl rfl ja jb h; exact heq_of_eq h
        exact aux (Finset.mem_filter.mp hc₁).2.1 (Finset.mem_filter.mp hc₂).2.1 heq)
      (fun j' hj' ↦ ⟨runSlice π r j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hsymm : (runEquiv π).symm (runSlice π r j') = ⟨r, j'⟩ :=
          symm_runSlice π r j'
        refine ⟨congrArg Sigma.fst hsymm, ?_⟩
        have hlt' := Fin.lt_def.mp (Finset.mem_filter.mp hj').2
        dsimp only [f, runRestriction_apply] at hlt'
        rw [Fin.lt_def]
        omega⟩, by
        have hsymm : (runEquiv π).symm (runSlice π r j') = ⟨r, j'⟩ :=
          symm_runSlice π r j'
        have aux : ∀ {r' : Fin (runComposition π).length}
            {j'' : Fin ((runComposition π).blocksFun r')}
            (heq : (⟨r', j''⟩ : Σ x, Fin ((runComposition π).blocksFun x)) = ⟨r, j'⟩)
            (hfst : r' = r), hfst ▸ j'' = j' := by
          rintro r' j'' heq rfl; exact eq_of_heq (Sigma.ext_iff.mp heq).2
        exact aux hsymm (congrArg Sigma.fst hsymm)⟩)
  rw [hsplit, card_filter_runEquiv_fst_lt π r] at hchar
  dsimp only [f, runRestriction_apply] at h0 hchar ⊢
  have h0_le : (runComposition π).sizeUpTo r.1 ≤ (α (runSlice π r j) : ℕ) := by
    rw [← h0]
    exact Fin.le_def.mpr (hmono_α (Fin.le_def.mpr (Nat.zero_le _)))
  omega

/-- **Lemma 2.10**: for any permutation `π : Equiv.Perm (Fin n)` and any run `r` of `π`,
subtracting the first entry `β 0` maps `runRestrictionSet π r` bijectively onto the set of
monotone Fubini rankings of length `(runComposition π).blocksFun r`. -/
noncomputable def runRestrictionEquivMonotone {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) :
    {β : Fin ((runComposition π).blocksFun r) → Fin n // β ∈ runRestrictionSet π r} ≃
      {f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
        IsFubiniRanking f ∧ Monotone f} where
  toFun β :=
    let hpos := blocksFun_pos (runComposition π) r
    ⟨fun j ↦ ⟨(β.1 j : ℕ) - (β.1 ⟨0, hpos⟩ : ℕ), by
      obtain ⟨α, hα, hβ_eq⟩ := mem_runRestrictionSet.mp β.2
      rw [← hβ_eq]
      have h0 := runRestriction_zero_eq_sizeUpTo hα r
      have hlt := runRestriction_lt_sizeUpTo_add hα r j
      omega⟩, by
      obtain ⟨α, hα, hβ_eq⟩ := mem_runRestrictionSet.mp β.2
      have hf_eq :
          (fun j ↦ (⟨(β.1 j : ℕ) - (β.1 ⟨0, hpos⟩ : ℕ), by
            rw [← hβ_eq]
            have h0 := runRestriction_zero_eq_sizeUpTo hα r
            have hlt := runRestriction_lt_sizeUpTo_add hα r j
            omega⟩ : Fin ((runComposition π).blocksFun r))) =
          (fun j ↦ ⟨(runRestriction π r α j : ℕ) - (runRestriction π r α ⟨0, hpos⟩ : ℕ), by
            have h0 := runRestriction_zero_eq_sizeUpTo hα r
            have hlt := runRestriction_lt_sizeUpTo_add hα r j
            omega⟩) := by
        ext j : 1
        simp only [hβ_eq]
      rw [hf_eq]
      exact runRestriction_sub_zero_spec hα⟩
  invFun f :=
    let β_all : ∀ r' : Fin (runComposition π).length,
        Fin ((runComposition π).blocksFun r') → Fin ((runComposition π).blocksFun r') :=
      fun r' ↦
        if h : r' = r then
          fun j' ↦ Fin.cast (congrArg (runComposition π).blocksFun h.symm)
            (f.1 (Fin.cast (congrArg (runComposition π).blocksFun h) j'))
        else id
    let α := glueRuns π β_all
    have hβ_all : ∀ r' : Fin (runComposition π).length,
        IsFubiniRanking (β_all r') ∧ Monotone (β_all r') := by
      intro r'
      by_cases h : r' = r
      · subst h
        simpa [β_all] using f.2
      · simp only [β_all, h, ↓reduceDIte]
        exact ⟨isFubiniRanking_of_perm 1, monotone_id⟩
    have hα_mem : α ∈ fubiniOutcomePreimage π :=
      mem_fubiniOutcomePreimage.mpr
        ⟨isFubiniRanking_glueRuns π β_all fun r' ↦ (hβ_all r').1,
          parkingOutcome_glueRuns π β_all hβ_all⟩
    ⟨runRestriction π r α, mem_runRestrictionSet.mpr ⟨α, hα_mem, rfl⟩⟩
  left_inv β := by
    apply Subtype.ext
    obtain ⟨α, hα, hβ_eq⟩ := mem_runRestrictionSet.mp β.2
    have h0 := runRestriction_zero_eq_sizeUpTo hα r
    ext j : 1
    dsimp only
    rw [Fin.ext_iff, runRestriction_apply, glueRuns_runSlice]
    simp only [↓reduceDIte, Fin.cast_eq_self]
    rw [← hβ_eq]
    have hmono := monotone_runRestriction hα r
    have hle : (runRestriction π r α ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) ≤
        (runRestriction π r α j : ℕ) :=
      Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.zero_le _)))
    omega
  right_inv f := by
    apply Subtype.ext
    ext j : 1
    rw [Fin.ext_iff]
    dsimp only
    rw [runRestriction_apply, runRestriction_apply, glueRuns_runSlice, glueRuns_runSlice]
    simp only [↓reduceDIte, Fin.cast_eq_self]
    have hf0 : (f.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) = 0 := by
      have hchar := (isFubiniRanking_iff_eq_card_lt f.1).mp f.2.1
        ⟨0, blocksFun_pos (runComposition π) r⟩
      have hemp : (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
          f.1 j' < f.1 ⟨0, blocksFun_pos (runComposition π) r⟩) = ∅ := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact f.2.2 (Fin.le_def.mpr (Nat.zero_le _))
      rw [hemp, Finset.card_empty] at hchar
      exact hchar
    rw [hf0, add_zero]
    omega

/-- Forward evaluation of `runRestrictionEquivMonotone`. -/
@[simp]
theorem runRestrictionEquivMonotone_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length)
    (β : {β : Fin ((runComposition π).blocksFun r) → Fin n // β ∈ runRestrictionSet π r})
    (j : Fin ((runComposition π).blocksFun r)) :
    ((runRestrictionEquivMonotone π r β).1 j : ℕ) =
      (β.1 j : ℕ) - (β.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) :=
  rfl

/-- Tie multiplicity inside `runRestriction π r α` equals the ambient preference count in `α`
for any `α ∈ fubiniOutcomePreimage π`. -/
theorem card_filter_runRestriction_eq {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ fubiniOutcomePreimage π) (r : Fin (runComposition π).length)
    (j : Fin ((runComposition π).blocksFun r)) :
    (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
        runRestriction π r α j' = runRestriction π r α j).card =
      prefCount α (α (runSlice π r j)) := by
  rw [prefCount_def]
  refine Finset.card_bij (fun j' _ ↦ runSlice π r j')
    (fun j' hj' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2⟩)
    (fun _ _ _ _ h ↦ (runSlice_strictMono π r).injective h)
    (fun c hc ↦ ?_)
  have hc_eq : α c = α (runSlice π r j) := (Finset.mem_filter.mp hc).2
  have hcr : ((runEquiv π).symm c).1 = r := by
    have hc_slice : c = runSlice π ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 :=
      eq_runSlice_symm π c
    rcases lt_trichotomy ((runEquiv π).symm c).1 r with hlt | heq | hgt
    · exact absurd (hc_slice ▸ lt_of_runSlice_lt hα hlt ((runEquiv π).symm c).2 j)
        (not_lt_of_ge hc_eq.ge)
    · exact heq
    · exact absurd (hc_slice ▸ lt_of_runSlice_lt hα hgt j ((runEquiv π).symm c).2)
        (not_lt_of_ge hc_eq.le)
  let j' : Fin ((runComposition π).blocksFun r) := hcr ▸ ((runEquiv π).symm c).2
  have hj'_slice : runSlice π r j' = c := by
    have aux : ∀ (p : (r' : Fin (runComposition π).length) × Fin ((runComposition π).blocksFun r'))
        (hp : p.1 = r), runSlice π r (hp ▸ p.2) = runSlice π p.1 p.2 := by
      rintro ⟨r', j₀⟩ rfl; rfl
    exact (aux ((runEquiv π).symm c) hcr).trans (runSlice_symm_eq π c)
  refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj'_slice⟩
  rw [runRestriction_apply, runRestriction_apply, hj'_slice, hc_eq]

/-- Shifting a restricted ranking via `runRestrictionEquivMonotone` preserves preference
multiplicities at all realized values. -/
theorem prefCount_runRestrictionEquivMonotone {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length)
    (β : {β : Fin ((runComposition π).blocksFun r) → Fin n // β ∈ runRestrictionSet π r})
    (j : Fin ((runComposition π).blocksFun r)) :
    prefCount (runRestrictionEquivMonotone π r β).1 ((runRestrictionEquivMonotone π r β).1 j) =
      (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦ β.1 j' = β.1 j).card := by
  obtain ⟨α, hα, hβ⟩ := mem_runRestrictionSet.mp β.2
  have hmono : Monotone β.1 := hβ ▸ monotone_runRestriction hα r
  rw [prefCount_def]
  congr 1
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
    runRestrictionEquivMonotone_apply]
  have hle1 : (β.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) ≤ (β.1 j' : ℕ) :=
    Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.zero_le _)))
  have hle2 : (β.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) ≤ (β.1 j : ℕ) :=
    Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.zero_le _)))
  omega

/-- A restricted tuple `β ∈ runRestrictionSet π r` has all entry multiplicities `≤ m` if and only
if its monotone normalization `runRestrictionEquivMonotone π r β` has all `prefCount ≤ m`. -/
theorem forall_prefCount_runRestrictionEquivMonotone_le_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length)
    (β : {β : Fin ((runComposition π).blocksFun r) → Fin n // β ∈ runRestrictionSet π r})
    (m : ℕ) :
    (∀ w : Fin ((runComposition π).blocksFun r),
        prefCount (runRestrictionEquivMonotone π r β).1 w ≤ m) ↔
      ∀ v : Fin n,
        (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦ β.1 j' = v).card ≤
          m := by
  constructor
  · intro h v
    by_cases hv : ∃ j : Fin ((runComposition π).blocksFun r), β.1 j = v
    · rcases hv with ⟨j, rfl⟩
      rw [← prefCount_runRestrictionEquivMonotone π r β j]
      exact h _
    · have h0 : (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
          β.1 j' = v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        exact fun heq ↦ hv ⟨j, heq⟩
      omega
  · intro h w
    by_cases hw : ∃ j : Fin ((runComposition π).blocksFun r),
        (runRestrictionEquivMonotone π r β).1 j = w
    · rcases hw with ⟨j, rfl⟩
      rw [prefCount_runRestrictionEquivMonotone π r β j]
      exact h _
    · have h0 : prefCount (runRestrictionEquivMonotone π r β).1 w = 0 := by
        rw [prefCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        exact fun heq ↦ hw ⟨j, heq⟩
      omega

/-- **Lemma 2.10 (cardinality)**: the restriction set `FR_τ` for run `r` of `π` has cardinality
`2 ^ ((runComposition π).blocksFun r - 1)`. -/
theorem card_runRestrictionSet {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) :
    (runRestrictionSet π r).card = 2 ^ ((runComposition π).blocksFun r - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (runRestrictionEquivMonotone π r),
    Fintype.card_subtype]
  exact card_monotone_fubiniRankings (blocksFun_pos (runComposition π) r)

/-- Explicit bijection between `fubiniOutcomePreimage π` and independent tuples of per-run
monotone Fubini rankings. -/
noncomputable def fubiniOutcomeEquivMonotoneTuple {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {α : Fin n → Fin n // α ∈ fubiniOutcomePreimage π} ≃
      ∀ r : Fin (runComposition π).length,
        {f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
          IsFubiniRanking f ∧ Monotone f} where
  toFun α r :=
    runRestrictionEquivMonotone π r
      ⟨runRestriction π r α.1, mem_runRestrictionSet.mpr ⟨α.1, α.2, rfl⟩⟩
  invFun f :=
    ⟨glueRuns π (fun r ↦ (f r).1), mem_fubiniOutcomePreimage.mpr
      ⟨isFubiniRanking_glueRuns π (fun r ↦ (f r).1) (fun r ↦ (f r).2.1),
        parkingOutcome_glueRuns π (fun r ↦ (f r).1) (fun r ↦ (f r).2)⟩⟩
  left_inv α := by
    apply Subtype.ext
    ext c : 1
    have hc : c = runSlice π ((runEquiv π).symm c).1 ((runEquiv π).symm c).2 :=
      eq_runSlice_symm π c
    set r := ((runEquiv π).symm c).1
    set j := ((runEquiv π).symm c).2
    rw [hc]
    dsimp only
    rw [Fin.ext_iff, glueRuns_runSlice, runRestrictionEquivMonotone_apply]
    change (runComposition π).sizeUpTo r.1 + ((runRestriction π r α.1 j : ℕ) -
      (runRestriction π r α.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ)) =
      (α.1 (runSlice π r j) : ℕ)
    rw [runRestriction_zero_eq_sizeUpTo α.2 r]
    have hmono := monotone_runRestriction α.2 r
    have hle : (runRestriction π r α.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) ≤
        (runRestriction π r α.1 j : ℕ) :=
      Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.zero_le _)))
    rw [runRestriction_zero_eq_sizeUpTo α.2 r] at hle
    rw [runRestriction_apply] at hle ⊢
    omega
  right_inv f := by
    ext1 r
    apply Subtype.ext
    ext j : 1
    rw [Fin.ext_iff]
    dsimp only
    rw [runRestrictionEquivMonotone_apply]
    dsimp only [runRestriction_apply]
    rw [glueRuns_runSlice, glueRuns_runSlice]
    have hf0 : ((f r).1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) = 0 := by
      have hchar := (isFubiniRanking_iff_eq_card_lt (f r).1).mp (f r).2.1
        ⟨0, blocksFun_pos (runComposition π) r⟩
      have hemp : (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
          (f r).1 j' < (f r).1 ⟨0, blocksFun_pos (runComposition π) r⟩) = ∅ := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact (f r).2.2 (Fin.le_def.mpr (Nat.zero_le _))
      rw [hemp, Finset.card_empty] at hchar
      exact hchar
    rw [hf0, add_zero]
    omega

/-- Forward evaluation of `fubiniOutcomeEquivMonotoneTuple`. -/
@[simp]
theorem fubiniOutcomeEquivMonotoneTuple_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : {α : Fin n → Fin n // α ∈ fubiniOutcomePreimage π})
    (r : Fin (runComposition π).length) :
    (fubiniOutcomeEquivMonotoneTuple π α r).1 =
      (runRestrictionEquivMonotone π r
        ⟨runRestriction π r α.1, mem_runRestrictionSet.mpr ⟨α.1, α.2, rfl⟩⟩).1 :=
  rfl

/-- Inverse evaluation of `fubiniOutcomeEquivMonotoneTuple`. -/
@[simp]
theorem fubiniOutcomeEquivMonotoneTuple_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : ∀ r : Fin (runComposition π).length,
      {g : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
        IsFubiniRanking g ∧ Monotone g}) :
    ((fubiniOutcomeEquivMonotoneTuple π).symm f).1 = glueRuns π (fun r ↦ (f r).1) :=
  rfl

/-- All preference counts of `α ∈ fubiniOutcomePreimage π` are bounded by `m` if and only if
each per-run monotone component `(fubiniOutcomeEquivMonotoneTuple π α r).1` has all preference
counts bounded by `m`. -/
theorem forall_prefCount_fubiniOutcomeEquivMonotoneTuple_le_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : {α : Fin n → Fin n // α ∈ fubiniOutcomePreimage π}) (m : ℕ) :
    (∀ v : Fin n, prefCount α.1 v ≤ m) ↔
      ∀ (r : Fin (runComposition π).length) (w : Fin ((runComposition π).blocksFun r)),
        prefCount (fubiniOutcomeEquivMonotoneTuple π α r).1 w ≤ m := by
  have hval : α.1 = glueRuns π (fun r ↦ (fubiniOutcomeEquivMonotoneTuple π α r).1) := by
    have hsymm : ((fubiniOutcomeEquivMonotoneTuple π).symm
        (fubiniOutcomeEquivMonotoneTuple π α)).1 = α.1 :=
      congrArg Subtype.val ((fubiniOutcomeEquivMonotoneTuple π).symm_apply_apply α)
    rw [fubiniOutcomeEquivMonotoneTuple_symm_apply] at hsymm
    exact hsymm.symm
  conv_lhs => rw [hval]
  exact prefCount_glueRuns_le_iff π (fun r ↦ (fubiniOutcomeEquivMonotoneTuple π α r).1) m

/-- Bijection between `fubiniOutcomePreimage π` and independent choices of one restricted tuple in
`runRestrictionSet π r` for each run `r` of `π`. -/
noncomputable def fubiniOutcomeEquivRunRestrictions {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {α : Fin n → Fin n // α ∈ fubiniOutcomePreimage π} ≃
      ∀ r : Fin (runComposition π).length,
        {β : Fin ((runComposition π).blocksFun r) → Fin n // β ∈ runRestrictionSet π r} :=
  (fubiniOutcomeEquivMonotoneTuple π).trans
    (Equiv.piCongrRight fun r ↦ (runRestrictionEquivMonotone π r).symm)

/-- Forward evaluation of `fubiniOutcomeEquivRunRestrictions` at run `r` returns
`runRestriction π r α.1`. -/
@[simp]
theorem fubiniOutcomeEquivRunRestrictions_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : {α : Fin n → Fin n // α ∈ fubiniOutcomePreimage π})
    (r : Fin (runComposition π).length) :
    (fubiniOutcomeEquivRunRestrictions π α r).1 = runRestriction π r α.1 := by
  dsimp only [fubiniOutcomeEquivRunRestrictions, Equiv.trans_apply, Equiv.piCongrRight_apply,
    fubiniOutcomeEquivMonotoneTuple]
  exact congrArg Subtype.val ((runRestrictionEquivMonotone π r).symm_apply_apply
    ⟨runRestriction π r α.1, mem_runRestrictionSet.mpr ⟨α.1, α.2, rfl⟩⟩)

/-- **Corollary 2.2 (power-of-two formula)**: for every `1 ≤ n` and `π : Equiv.Perm (Fin n)`, the
number of Fubini rankings with parking outcome `π` equals `2 ^ (n - runCount π)`. -/
theorem card_fubiniOutcomePreimage {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (fubiniOutcomePreimage π).card = 2 ^ (n - runCount π) := by
  classical
  let e : {α : Fin n → Fin n // α ∈ fubiniOutcomePreimage π} ≃
      {α : Fin n → Fin n // ∃ hα : IsFubiniRanking α,
        parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_fubiniOutcomePreimage
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (e.trans (fubiniOutcomeEquivFlattenPreimage π)),
    card_flatten_preimage hn π]

/-- **Corollary 2.2 / Remark 2.4 (product over runs)**: the number of Fubini rankings with
parking outcome `π` equals the product over all runs `τ_r` of the number of Fubini rankings of
length `len(τ_r)` with identity parking outcome. -/
theorem card_fubiniOutcomePreimage_eq_prod {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (fubiniOutcomePreimage π).card =
      ∏ r : Fin (runComposition π).length,
        (fubiniOutcomePreimage (1 : Equiv.Perm (Fin ((runComposition π).blocksFun r)))).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (fubiniOutcomeEquivMonotoneTuple π), Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have heq : Fintype.card
      {f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
        IsFubiniRanking f ∧ Monotone f} =
      (fubiniOutcomePreimage (1 : Equiv.Perm (Fin ((runComposition π).blocksFun r)))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
    rw [mem_fubiniOutcomePreimage]
    constructor
    · rintro ⟨hf, hmono⟩
      exact ⟨hf, (parkingOutcome_eq_one_iff_monotone hf).mpr hmono⟩
    · rintro ⟨hf, hout⟩
      exact ⟨hf, (parkingOutcome_eq_one_iff_monotone hf).mp hout⟩
  exact heq

/-! ### Section 2 witnesses (`π = 1324` and `π = 36145278`) -/

/-- Example following Definition 2.2 (`arXiv:2603.00693v1`, L721–L724): for `π = 1324`
(0-indexed `![0, 2, 1, 3]`) and its second run `τ = 24` (`r = 1`),
`fubiniOutcomePreimage π` consists of `{(1,3,1,3), (1,3,1,4), (1,3,2,3), (1,3,2,4)}` and
`runRestrictionSet π r = {(3, 3), (3, 4)}`. -/
theorem runRestriction_witness_1324 :
    let π : Equiv.Perm (Fin 4) :=
      Equiv.mk (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] : Fin 4 → Fin 4)
        (by decide) (by decide)
    (fubiniOutcomePreimage π).card = 4 ∧
      (∀ α ∈ ({![0, 2, 0, 2], ![0, 2, 0, 3], ![0, 2, 1, 2], ![0, 2, 1, 3]} :
          Finset (Fin 4 → Fin 4)), α ∈ fubiniOutcomePreimage π) ∧
      ∃ r : Fin (runComposition π).length,
        r.1 = 1 ∧ (runComposition π).blocksFun r = 2 ∧
          (runRestrictionSet π r).card = 2 := by
  intro π
  have hrun_len : (runComposition π).length = 2 := by
    have hdesc : permDescentIndices π = {⟨1, by decide⟩} := by
      ext j; fin_cases j <;> decide
    have hrc : π.descentCount = 1 := by
      rw [← card_permDescentIndices, hdesc]; decide
    rw [length_runComposition_of_pos (by decide), hrc]
  have hrc : runCount π = 2 := by
    rw [runCount_def, hrun_len]
  have hcard : (fubiniOutcomePreimage π).card = 4 := by
    rw [card_fubiniOutcomePreimage (by decide) π, hrc]
    decide
  have hmem : ∀ α ∈ ({![0, 2, 0, 2], ![0, 2, 0, 3], ![0, 2, 1, 2], ![0, 2, 1, 3]} :
      Finset (Fin 4 → Fin 4)), α ∈ fubiniOutcomePreimage π := by
    intro α hα
    have hpinv : π⁻¹ = π := by ext i; fin_cases i <;> decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl
    · refine mem_fubiniOutcomePreimage.mpr ⟨by decide, ?_⟩
      exact (parkingOutcome_eq_of_spec (![0, 2, 0, 2] : Fin 4 → Fin 4)
        (isParkingFunction_of_isFubiniRanking (by decide)) π (by decide) (by decide)).trans hpinv
    · refine mem_fubiniOutcomePreimage.mpr ⟨by decide, ?_⟩
      exact (parkingOutcome_eq_of_spec (![0, 2, 0, 3] : Fin 4 → Fin 4)
        (isParkingFunction_of_isFubiniRanking (by decide)) π (by decide) (by decide)).trans hpinv
    · refine mem_fubiniOutcomePreimage.mpr ⟨by decide, ?_⟩
      exact (parkingOutcome_eq_of_spec (![0, 2, 1, 2] : Fin 4 → Fin 4)
        (isParkingFunction_of_isFubiniRanking (by decide)) π (by decide) (by decide)).trans hpinv
    · refine mem_fubiniOutcomePreimage.mpr ⟨by decide, ?_⟩
      exact (parkingOutcome_eq_of_spec (![0, 2, 1, 3] : Fin 4 → Fin 4)
        (isParkingFunction_of_isFubiniRanking (by decide)) π (by decide) (by decide)).trans hpinv
  have hcomp : runComposition π = ⟨[2, 2], by decide, by decide⟩ := by
    apply Composition.boundaries_injective 4
    have hdesc : permDescentIndices π = {⟨1, by decide⟩} := by
      ext j; fin_cases j <;> decide
    ext x
    rw [mem_boundaries_runComposition, hdesc]
    fin_cases x <;> decide
  let r : Fin (runComposition π).length := ⟨1, by rw [hrun_len]; decide⟩
  have hblk : (runComposition π).blocksFun r = 2 := by
    change (runComposition π).blocks[1]'(by rw [Composition.blocks_length]; exact r.isLt) = 2
    simp [hcomp]
  have hrc_card : (runRestrictionSet π r).card = 2 := by
    rw [card_runRestrictionSet π r, hblk]
    decide
  exact ⟨hcard, hmem, r, rfl, hblk, hrc_card⟩

/-- Example following Remark 2.4 (`arXiv:2603.00693v1`, L835–L921): the length-`8` permutation
`π = 36145278` (0-indexed `![2, 5, 0, 3, 4, 1, 6, 7]`) has runs of lengths `[2, 3, 3]`,
`(fubiniOutcomePreimage π).card = 32`, and contains `(3, 6, 1, 3, 3, 1, 6, 6)` and
`(3, 6, 1, 4, 5, 2, 7, 8)`. -/
theorem runRestriction_witness_36145278 :
    let π : Equiv.Perm (Fin 8) :=
      Equiv.mk (![2, 5, 0, 3, 4, 1, 6, 7] : Fin 8 → Fin 8)
        (![2, 5, 0, 3, 4, 1, 6, 7] : Fin 8 → Fin 8) (by decide) (by decide)
    (runComposition π).blocks = [2, 3, 3] ∧
      (fubiniOutcomePreimage π).card = 32 ∧
      (![2, 5, 0, 2, 2, 0, 5, 5] : Fin 8 → Fin 8) ∈ fubiniOutcomePreimage π ∧
      (![2, 5, 0, 3, 4, 1, 6, 7] : Fin 8 → Fin 8) ∈ fubiniOutcomePreimage π := by
  intro π
  have hdesc : permDescentIndices π = {⟨1, by decide⟩, ⟨4, by decide⟩} := by
    ext j; fin_cases j <;> decide
  have hcomp : runComposition π = ⟨[2, 3, 3], by decide, by decide⟩ := by
    apply Composition.boundaries_injective 8
    ext x
    rw [mem_boundaries_runComposition, hdesc]
    fin_cases x <;> decide
  have hblks : (runComposition π).blocks = [2, 3, 3] := by rw [hcomp]
  have hrc : runCount π = 3 := by
    rw [runCount_def]
    simp [Composition.length, hblks]
  have hcard : (fubiniOutcomePreimage π).card = 32 := by
    rw [card_fubiniOutcomePreimage (by decide) π, hrc]
    decide
  have hmem1 : (![2, 5, 0, 2, 2, 0, 5, 5] : Fin 8 → Fin 8) ∈ fubiniOutcomePreimage π := by
    rw [mem_fubiniOutcomePreimage]
    refine ⟨by decide, ?_⟩
    have hpinv : π⁻¹ = π := by ext i; fin_cases i <;> decide
    have hout : parkingOutcome (![2, 5, 0, 2, 2, 0, 5, 5] : Fin 8 → Fin 8)
        (isParkingFunction_of_isFubiniRanking (by decide)) = π⁻¹ :=
      parkingOutcome_eq_of_spec (![2, 5, 0, 2, 2, 0, 5, 5] : Fin 8 → Fin 8)
        (isParkingFunction_of_isFubiniRanking (by decide)) π (by decide) (by decide)
    exact hout.trans hpinv
  have hmem2 : (![2, 5, 0, 3, 4, 1, 6, 7] : Fin 8 → Fin 8) ∈ fubiniOutcomePreimage π := by
    rw [mem_fubiniOutcomePreimage]
    have hcoe : (![2, 5, 0, 3, 4, 1, 6, 7] : Fin 8 → Fin 8) = (π : Fin 8 → Fin 8) := rfl
    refine ⟨by rw [hcoe]; exact isFubiniRanking_of_perm π, ?_⟩
    have hpinv : π⁻¹ = π := by ext i; fin_cases i <;> decide
    simp [hcoe, hpinv]
  exact ⟨hblks, hcard, hmem1, hmem2⟩

/-! ### Eulerian number formulas for `Nat.orderedBell n` (Corollary 2.3 and Eq. 1–2) -/

/-- Every Fubini ranking has a unique parking outcome, so summing `(fubiniOutcomePreimage π).card`
over all `π : Equiv.Perm (Fin n)` yields `Nat.orderedBell n`. -/
theorem orderedBell_eq_sum_card_fubiniOutcomePreimage (n : ℕ) :
    Nat.orderedBell n = ∑ π : Equiv.Perm (Fin n), (fubiniOutcomePreimage π).card := by
  rw [← card_fubiniRankings, fubiniRankings_def]
  have hfib : (Finset.univ.filter (IsFubiniRanking (n := n))).card =
      ∑ π : Equiv.Perm (Fin n),
        ((Finset.univ.filter (IsFubiniRanking (n := n))).filter fun α ↦
          ∃ hα : IsFubiniRanking α,
            parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π).card := by
    have hbij :
        (Finset.univ.filter (IsFubiniRanking (n := n))).card =
          (Finset.univ : Finset {α : Fin n → Fin n // IsFubiniRanking α}).card := by
      rw [Finset.card_univ, Fintype.card_subtype]
    rw [hbij, Finset.card_eq_sum_card_fiberwise
      (f := fun α : {α : Fin n → Fin n // IsFubiniRanking α} ↦
        parkingOutcome α.1 (isParkingFunction_of_isFubiniRanking α.2))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    refine Finset.card_bij (fun α _ ↦ α.1)
      (fun α hα ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩,
          ⟨α.2, (Finset.mem_filter.mp hα).2⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun α hα ↦ by
        rcases Finset.mem_filter.mp hα with ⟨_, ⟨hα_fub, hout⟩⟩
        exact ⟨⟨α, hα_fub⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, rfl⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun π _ ↦ congrArg Finset.card ?_
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fubiniOutcomePreimage]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩⟩

/-- **Corollary 2.3**: for every `1 ≤ n`, `Nat.orderedBell n` equals
`∑ k ∈ Finset.Icc 1 n, 2 ^ (n - k) * Nat.eulerianNumber n (k - 1)`. -/
theorem orderedBell_eq_sum_two_pow_mul_eulerian {n : ℕ} (hn : 1 ≤ n) :
    Nat.orderedBell n =
      ∑ k ∈ Finset.Icc 1 n, 2 ^ (n - k) * Nat.eulerianNumber n (k - 1) := by
  rw [orderedBell_eq_sum_card_fubiniOutcomePreimage]
  have hcongr : ∑ π : Equiv.Perm (Fin n), (fubiniOutcomePreimage π).card =
      ∑ π : Equiv.Perm (Fin n), 2 ^ (n - runCount π) :=
    Finset.sum_congr rfl fun π _ ↦ card_fubiniOutcomePreimage hn π
  rw [hcongr]
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      runCount π ∈ Finset.Icc 1 n := by
    intro π _
    rw [Finset.mem_Icc, runCount_eq]
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hle := π.descentCount_le_pred
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hterm : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ runCount π = k),
      2 ^ (n - runCount π) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ runCount π = k).card * 2 ^ (n - k) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2 ^ (n - k))
      (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]), Finset.sum_const, smul_eq_mul]
  rw [hterm, mul_comm]
  congr 1
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ runCount π = k) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount = k - 1 := by
    ext π
    have hn0 : n ≠ 0 := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, runCount_eq, hn0, ↓reduceIte]
    omega
  rw [hfilt, Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-- **Equation (1) / Section 1–2**: for every `1 ≤ n`, Eulerian symmetry yields
`Nat.orderedBell n = ∑ k ∈ Finset.range n, 2 ^ k * Nat.eulerianNumber n k`. -/
theorem orderedBell_eq_sum_eulerian_alt {n : ℕ} (hn : 1 ≤ n) :
    Nat.orderedBell n = ∑ k ∈ Finset.range n, 2 ^ k * Nat.eulerianNumber n k := by
  rw [orderedBell_eq_sum_two_pow_mul_eulerian hn]
  have hsum : ∑ k ∈ Finset.Icc 1 n, 2 ^ (n - k) * Nat.eulerianNumber n (k - 1) =
      ∑ k ∈ Finset.range n, 2 ^ (n - 1 - k) * Nat.eulerianNumber n k := by
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := (Finset.mem_Icc.mp hk₁).1
        have h2 := (Finset.mem_Icc.mp hk₂).1
        omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩, by simp⟩)
      (fun k hk ↦ by
        have h1 := (Finset.mem_Icc.mp hk).1
        congr 2
        omega)
  rw [hsum, ← Finset.sum_range_reflect (fun k ↦ 2 ^ k * Nat.eulerianNumber n k) n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < n := Finset.mem_range.mp hk
  rw [Nat.eulerianNumber_sub hn hkm]

end Papers.arxiv_2603_00693
