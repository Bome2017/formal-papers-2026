module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Nidhögg, "Certified Split Windows
   for Parallel Lexing: Recovering Boundaries Where No Byte Certifies", arXiv:2608.09761,
   https://arxiv.org/abs/2608.09761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09761.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Key-Deduplicated BFS Decision Procedure

This module formalizes Theorem 2 (`thm:decision`) of Section 5 of Nicklas Nidhögg, *Certified
Split Windows for Parallel Lexing: Recovering Boundaries Where No Byte Certifies*
(`arXiv:2608.09761`).

## Main definitions

- `keyIsEmptyFin`, `keyIsCertifiedFin`, `keyStepFin`: computable finite-state key predicates and
  transition function on `CloudKey M`.
- `BFSResult`: structured output recording the shortest certified window (if any), the set of
  retained keys, and the number of expanded keys.
- `bfsSearch`: computable breadth-first search over windows, deduplicated on `CloudKey M`.
- `decideModelAdmitsWindow`: computable `Decidable (ModelAdmitsWindow M)` instance derived from
  `bfsSearch`.

## Main results

- `keyStepFin_eq_keyStep`: exact agreement between the computable saturated-sum step and `keyStep`.
- `bfsSearch_some_spec`: positive correctness and minimum-length optimality.
- `bfsSearch_none_iff`: completeness (exhaustion proves the model admits no window at any length).
- `bfsSearch_retainedKeys_le`: retained and expanded key counts are bounded by $6^{|Q^+|}$.
- `bfsSearch_work_bounds`, `bfsSearch_byte_bounds`: exact expansion, live-state transition work,
  and stored-cell bounds, including the 256-byte alphabet specialization.
-/

public section

namespace Papers.arxiv_2608_09761

universe u v

variable {α : Type u} {σ : Type v}

/-- Computable emptiness test on `CloudKey M` for finite live states. -/
def keyIsEmptyFin (M : DFA α σ) [Fintype (LiveState M)] (k : CloudKey M) : Bool :=
  decide (∀ q : LiveState M, k.before q = false ∧ k.inWindow q = 0)

theorem keyIsEmptyFin_eq_true_iff (M : DFA α σ) [Fintype (LiveState M)] (k : CloudKey M) :
    keyIsEmptyFin M k = true ↔ keyIsEmpty M k := by
  simp [keyIsEmptyFin, keyIsEmpty_iff]

/-- Computable certification test on `CloudKey M`: `B = ∅` and total saturated count `= 1`. -/
def keyIsCertifiedFin (M : DFA α σ) [Fintype (LiveState M)] (k : CloudKey M) : Bool :=
  decide ((∀ q : LiveState M, k.before q = false) ∧
    (∑ q : LiveState M, (k.inWindow q).val) = 1)

theorem keyIsCertifiedFin_eq_true_iff (M : DFA α σ) [Fintype (LiveState M)] (k : CloudKey M) :
    keyIsCertifiedFin M k = true ↔ keyIsCertified M k := by
  classical
  simp only [keyIsCertifiedFin, decide_eq_true_eq, keyIsCertified_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hsum
    have hex : ∃ q ∈ (Finset.univ : Finset (LiveState M)), 0 < (k.inWindow q).val := by
      by_contra hall
      push Not at hall
      have h0 : ∑ q : LiveState M, (k.inWindow q).val = 0 :=
        Finset.sum_eq_zero fun q hq ↦ Nat.eq_zero_of_le_zero (hall q hq)
      omega
    rcases hex with ⟨q, _, hqpos⟩
    have hsplit : (k.inWindow q).val +
        ∑ q' ∈ Finset.univ.erase q, (k.inWindow q').val = 1 := by
      rw [Finset.add_sum_erase _ (fun x : LiveState M ↦ (k.inWindow x).val) (Finset.mem_univ q)]
      exact hsum
    have hqval : (k.inWindow q).val = 1 := by omega
    have hrest : ∑ q' ∈ Finset.univ.erase q, (k.inWindow q').val = 0 := by omega
    refine ⟨q, Fin.ext hqval, fun q' hne ↦ ?_⟩
    have hmem : q' ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q'⟩
    have hq'0 : (k.inWindow q').val = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest) q' hmem
    exact Fin.ext hq'0
  · rintro ⟨q, hq1, hqother⟩
    rw [← Finset.add_sum_erase _ (fun x : LiveState M ↦ (k.inWindow x).val) (Finset.mem_univ q)]
    have hrest : ∑ q' ∈ Finset.univ.erase q, (k.inWindow q').val = 0 :=
      Finset.sum_eq_zero fun q' hmem ↦ by
        have hne : q' ≠ q := (Finset.mem_erase.mp hmem).1
        simp [hqother q' hne]
    simp [hq1, hrest]

/-- Computable key transition $\mathrm{keyStepFin}(k, b)$ on finite live states, summing incoming
saturated counts and saturating at `2`. -/
def keyStepFin (M : DFA α σ) [Fintype (LiveState M)] [DecidableEq σ]
    [DecidablePred (· ∈ M.accept)] [Decidable (IsReentrant M)] [Decidable (IsLive M M.start)]
    (k : CloudKey M) (b : α) : CloudKey M :=
  let gate : Bool :=
    decide (∃ q : LiveState M, (k.before q = true ∨ k.inWindow q ≠ 0) ∧ q.1 ∈ M.accept)
  let ren : Bool :=
    if hst : IsLive M M.start then
      decide (¬ IsReentrant M) && k.before ⟨M.start, hst⟩
    else false
  { before := fun q' ↦
      decide (∃ q : LiveState M, k.before q = true ∧
        (IsReentrant M ∨ q.1 ≠ M.start) ∧ M.step q.1 b = q'.1)
    inWindow := fun q' ↦
      let oldSum : ℕ :=
        ∑ q ∈ Finset.univ.filter (fun q : LiveState M ↦ M.step q.1 b = q'.1), (k.inWindow q).val
      let fresh : ℕ := if M.step M.start b = q'.1 ∧ (gate = true ∨ ren = true) then 1 else 0
      ⟨min 2 (oldSum + fresh), by omega⟩ }

theorem keyStepFin_eq_keyStep (M : DFA α σ) [Fintype (LiveState M)] [DecidableEq σ]
    [DecidablePred (· ∈ M.accept)] [Decidable (IsReentrant M)] [Decidable (IsLive M M.start)]
    (k : CloudKey M) (b : α) :
    keyStepFin M k b = keyStep M k b := by
  classical
  have hfresh_iff : ∀ q' : LiveState M,
      (M.step M.start b = q'.1 ∧
        (decide (∃ q : LiveState M, (k.before q = true ∨ k.inWindow q ≠ 0) ∧ q.1 ∈ M.accept) =
            true ∨
          (if hst : IsLive M M.start then
            decide (¬ IsReentrant M) && k.before ⟨M.start, hst⟩
          else false) = true)) ↔
      keyFreshAt M k b q' := by
    intro q'
    simp only [keyFreshAt_iff, keyGateOpen_iff, keyRenameFires_iff, decide_eq_true_eq]
    refine and_congr_right fun _ ↦ or_congr_right ?_
    by_cases hst : IsLive M M.start
    · simp [hst]
    · simp [hst]
  ext q'
  · apply Bool.eq_iff_iff.mpr
    rw [keyStep_before_eq_true_iff]
    simp [keyStepFin]
  · set P : Finset (LiveState M) :=
      Finset.univ.filter (fun q : LiveState M ↦ M.step q.1 b = q'.1)
    set oldSum : ℕ := ∑ q ∈ P, (k.inWindow q).val
    set fresh : ℕ :=
      if M.step M.start b = q'.1 ∧
        (decide (∃ q : LiveState M, (k.before q = true ∨ k.inWindow q ≠ 0) ∧ q.1 ∈ M.accept) =
            true ∨
          (if hst : IsLive M M.start then
            decide (¬ IsReentrant M) && k.before ⟨M.start, hst⟩
          else false) = true) then 1 else 0
    have hfresh_eq : fresh = if keyFreshAt M k b q' then 1 else 0 := by
      simp only [fresh, hfresh_iff q']
    have hold0 : oldSum = 0 ↔ ∀ q : LiveState M, M.step q.1 b = q'.1 → k.inWindow q = 0 := by
      simp only [oldSum, P, Finset.sum_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h q hst; exact Fin.ext (h q hst)
      · intro h q hst; simp [h q hst]
    have hold1 : oldSum = 1 ↔
        ∃ q : LiveState M, M.step q.1 b = q'.1 ∧ k.inWindow q = 1 ∧
          ∀ q₂ : LiveState M, M.step q₂.1 b = q'.1 → q₂ ≠ q → k.inWindow q₂ = 0 := by
      constructor
      · intro h1
        have hex : ∃ q ∈ P, 0 < (k.inWindow q).val := by
          by_contra hall
          push Not at hall
          have h0 : oldSum = 0 := Finset.sum_eq_zero fun q hq ↦ Nat.eq_zero_of_le_zero (hall q hq)
          omega
        rcases hex with ⟨q, hqP, hqpos⟩
        have hsplit : (k.inWindow q).val + ∑ q₂ ∈ P.erase q, (k.inWindow q₂).val = 1 := by
          rw [Finset.add_sum_erase P (fun x : LiveState M ↦ (k.inWindow x).val) hqP]
          exact h1
        have hqval : (k.inWindow q).val = 1 := by omega
        have hrest : ∑ q₂ ∈ P.erase q, (k.inWindow q₂).val = 0 := by omega
        refine ⟨q, (Finset.mem_filter.mp hqP).2, Fin.ext hqval, fun q₂ hst₂ hne ↦ ?_⟩
        have hmem : q₂ ∈ P.erase q :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst₂⟩⟩
        exact Fin.ext ((Finset.sum_eq_zero_iff.mp hrest) q₂ hmem)
      · rintro ⟨q, hst, hq1, hother⟩
        have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
        have hsplit : oldSum = (k.inWindow q).val + ∑ q₂ ∈ P.erase q, (k.inWindow q₂).val :=
          (Finset.add_sum_erase P (fun x : LiveState M ↦ (k.inWindow x).val) hqP).symm
        rw [hsplit]
        have hrest : ∑ q₂ ∈ P.erase q, (k.inWindow q₂).val = 0 :=
          Finset.sum_eq_zero fun q₂ hmem ↦ by
            obtain ⟨hne, hq₂P⟩ := Finset.mem_erase.mp hmem
            simp [hother q₂ (Finset.mem_filter.mp hq₂P).2 hne]
        simp [hq1, hrest]
    have hfin_val : ((keyStepFin M k b).inWindow q').val = min 2 (oldSum + fresh) := rfl
    rw [hfin_val]
    by_cases h0 : (keyStep M k b).inWindow q' = 0
    · rw [h0]
      obtain ⟨ha0, hnfr⟩ := keyStep_inWindow_eq_zero_iff.mp h0
      have ho0 : oldSum = 0 := hold0.mpr ha0
      have hf0 : fresh = 0 := by simp [hfresh_eq, hnfr]
      simp [ho0, hf0]
    · by_cases h1 : (keyStep M k b).inWindow q' = 1
      · rw [h1]
        rcases keyStep_inWindow_eq_one_iff.mp h1 with ⟨ha0, hfr⟩ | ⟨ha1, hnfr⟩
        · have ho0 : oldSum = 0 := hold0.mpr ha0
          have hf1 : fresh = 1 := by simp [hfresh_eq, hfr]
          simp [ho0, hf1]
        · have ho1 : oldSum = 1 := hold1.mpr ha1
          have hf0 : fresh = 0 := by simp [hfresh_eq, hnfr]
          simp [ho1, hf0]
      · have h2 : (keyStep M k b).inWindow q' = 2 := by
          have hlt := ((keyStep M k b).inWindow q').isLt
          have hv0 : ((keyStep M k b).inWindow q').val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hv1 : ((keyStep M k b).inWindow q').val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          exact Fin.ext (by omega)
        rw [h2]
        have hge2 : 2 ≤ oldSum + fresh := by
          by_contra hlt
          push Not at hlt
          by_cases hfr : keyFreshAt M k b q'
          · have hf1 : fresh = 1 := by simp [hfresh_eq, hfr]
            have ho0 : oldSum = 0 := by omega
            exact h1 (keyStep_inWindow_eq_one_iff.mpr (Or.inl ⟨hold0.mp ho0, hfr⟩))
          · have hf0 : fresh = 0 := by simp [hfresh_eq, hfr]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show oldSum ≤ 1 by omega) with ho0 | ho1
            · exact h0 (keyStep_inWindow_eq_zero_iff.mpr ⟨hold0.mp ho0, hfr⟩)
            · exact h1 (keyStep_inWindow_eq_one_iff.mpr (Or.inr ⟨hold1.mp ho1, hfr⟩))
        simp [Nat.min_eq_left hge2]

/-- Output of the key-deduplicated breadth-first search: the shortest certified window (if any),
the set of retained keys, and the number of expanded keys. -/
structure BFSResult (α : Type u) (M : DFA α σ) : Type (max u v) where
  /-- Shortest model-certified window found, or `none` if the quotient is exhausted. -/
  window : Option (List α)
  /-- All non-empty keys retained during the search. -/
  retainedKeys : Finset (CloudKey M)
  /-- Total number of keys expanded across all completed BFS layers. -/
  expandedKeys : ℕ

/-- Find the first certified `(key, word)` pair in a frontier list. -/
private def findCertified (M : DFA α σ) [Fintype (LiveState M)] :
    List (CloudKey M × List α) → Option (List α)
  | [] => none
  | (k, w) :: rest =>
    if keyIsCertifiedFin M k then some w else findCertified M rest

private theorem findCertified_eq_some (M : DFA α σ) [Fintype (LiveState M)]
    {l : List (CloudKey M × List α)} {w : List α}
    (h : findCertified M l = some w) :
    ∃ k : CloudKey M, (k, w) ∈ l ∧ keyIsCertified M k := by
  induction l with
  | nil => simp [findCertified] at h
  | cons kw rest ih =>
    rcases kw with ⟨k, w₀⟩
    simp only [findCertified] at h
    split_ifs at h with hc
    · injection h with hw
      subst hw
      exact ⟨k, List.mem_cons_self .., (keyIsCertifiedFin_eq_true_iff M k).mp hc⟩
    · obtain ⟨k', hmem, hcert⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hmem, hcert⟩

private theorem findCertified_eq_none (M : DFA α σ) [Fintype (LiveState M)]
    {l : List (CloudKey M × List α)}
    (h : findCertified M l = none) :
    ∀ p ∈ l, ¬ keyIsCertified M p.1 := by
  induction l with
  | nil => intro _ hp; simp at hp
  | cons kw rest ih =>
    rcases kw with ⟨k, w₀⟩
    simp only [findCertified] at h
    by_cases hc : keyIsCertifiedFin M k = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro hcert
        exact hc ((keyIsCertifiedFin_eq_true_iff M k).mpr hcert)
      · exact ih h p hp'

section BFSEngine

variable (M : DFA α σ) [Fintype (LiveState M)] [DecidableEq σ]
  [DecidablePred (· ∈ M.accept)] [Decidable (IsReentrant M)] [Decidable (IsLive M M.start)]

/-- Expand one frontier item `(k, w)` over all symbols in `syms`, deduplicating against `visited`
and skipping absorbing empty keys. -/
private def bfsExpandOne (k : CloudKey M) (w : List α) :
    List α → Finset (CloudKey M) → List (CloudKey M × List α) →
    Finset (CloudKey M) × List (CloudKey M × List α)
  | [], visited, acc => (visited, acc)
  | b :: bs, visited, acc =>
    let k' := keyStepFin M k b
    if keyIsEmptyFin M k' = true ∨ k' ∈ visited then
      bfsExpandOne k w bs visited acc
    else
      bfsExpandOne k w bs (insert k' visited) ((k', w ++ [b]) :: acc)

private theorem bfsExpandOne_mono (k : CloudKey M) (w : List α) (bs : List α)
    (visited : Finset (CloudKey M)) (acc : List (CloudKey M × List α)) :
    let res := bfsExpandOne M k w bs visited acc
    visited ⊆ res.1 ∧
    (∀ p ∈ acc, p ∈ res.2) ∧
    (∀ p ∈ res.2, p ∈ acc ∨ (p.1 ∈ res.1 ∧ p.1 ∉ visited)) := by
  induction bs generalizing visited acc with
  | nil =>
    exact ⟨Finset.Subset.refl _, fun _ hp ↦ hp, fun _ hp ↦ Or.inl hp⟩
  | cons b bs ih =>
    simp only [bfsExpandOne]
    set k' := keyStepFin M k b
    by_cases hskip : keyIsEmptyFin M k' = true ∨ k' ∈ visited
    · simp only [hskip, ↓reduceIte]
      exact ih visited acc
    · have hnotmem : k' ∉ visited := fun hm ↦ hskip (Or.inr hm)
      simp only [hskip, ↓reduceIte]
      obtain ⟨hsub, hacc, hnew⟩ := ih (insert k' visited) ((k', w ++ [b]) :: acc)
      refine ⟨Finset.Subset.trans (Finset.subset_insert k' visited) hsub,
        fun p hp ↦ hacc p (List.mem_cons_of_mem _ hp), fun p hp ↦ ?_⟩
      rcases hnew p hp with hcons | ⟨hin, hnotins⟩
      · rcases List.mem_cons.mp hcons with rfl | hmem_acc
        · exact Or.inr ⟨hsub (Finset.mem_insert_self _ _), hnotmem⟩
        · exact Or.inl hmem_acc
      · exact Or.inr ⟨hin, fun hmv ↦ hnotins (Finset.mem_insert_of_mem hmv)⟩

private theorem bfsExpandOne_spec (k : CloudKey M) (w : List α) (bs : List α)
    (visited : Finset (CloudKey M)) (acc : List (CloudKey M × List α))
    (hacc_sub : ∀ p ∈ acc, p.1 ∈ visited)
    (hacc_len : ∀ p ∈ acc, p.2.length = w.length + 1)
    (hacc_key : ∀ p ∈ acc, cloudKey M (runCloud M p.2) = p.1)
    (hacc_ne : ∀ p ∈ acc, ¬ keyIsEmpty M p.1)
    (hk : cloudKey M (runCloud M w) = k) :
    let res := bfsExpandOne M k w bs visited acc
    visited ⊆ res.1 ∧
    (∀ b ∈ bs, keyIsEmpty M (keyStep M k b) ∨ keyStep M k b ∈ res.1) ∧
    (∀ p ∈ res.2, p.1 ∈ res.1 ∧ p.2.length = w.length + 1 ∧
      cloudKey M (runCloud M p.2) = p.1 ∧ ¬ keyIsEmpty M p.1) ∧
    (∀ k' ∈ res.1, k' ∈ visited ∨ ∃ p ∈ res.2, p.1 = k') ∧
    res.1.card + acc.length = visited.card + res.2.length := by
  induction bs generalizing visited acc with
  | nil =>
    refine ⟨Finset.Subset.refl _, fun _ h ↦ by simp at h, ?_, fun _ h ↦ Or.inl h, rfl⟩
    intro p hp
    exact ⟨hacc_sub p hp, hacc_len p hp, hacc_key p hp, hacc_ne p hp⟩
  | cons b bs ih =>
    simp only [bfsExpandOne]
    set k' := keyStepFin M k b
    have hk'_eq : k' = keyStep M k b := keyStepFin_eq_keyStep M k b
    by_cases hskip : keyIsEmptyFin M k' = true ∨ k' ∈ visited
    · simp only [hskip, ↓reduceIte]
      have hih := ih visited acc hacc_sub hacc_len hacc_key hacc_ne
      refine ⟨hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · rcases hskip with hemp | hmem
        · left
          rw [← hk'_eq]
          exact (keyIsEmptyFin_eq_true_iff M k').mp hemp
        · right
          rw [← hk'_eq]
          exact hih.1 hmem
      · exact hih.2.1 c hc'
    · push Not at hskip
      have hcond : ¬ (keyIsEmptyFin M k' = true ∨ k' ∈ visited) := by
        rintro (h1 | h2)
        · exact hskip.1 h1
        · exact hskip.2 h2
      simp only [hcond, ↓reduceIte]
      have hk'_ne : ¬ keyIsEmpty M k' := by
        intro hemp
        exact hskip.1 ((keyIsEmptyFin_eq_true_iff M k').mpr hemp)
      have hk'_key : cloudKey M (runCloud M (w ++ [b])) = k' := by
        rw [runCloud_append_singleton,
          cloudKey_cloudStep (singleOccupancy_runCloud M w)
            (noInWindowAtStart_runCloud M w) (boundedOrigins_runCloud M w),
          hk, hk'_eq]
      have hih := ih (insert k' visited) ((k', w ++ [b]) :: acc)
        (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hacc_sub p hp'))
        (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp
          · exact hacc_len p hp')
        (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hk'_key
          · exact hacc_key p hp')
        (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hk'_ne
          · exact hacc_ne p hp')
      have hmono := bfsExpandOne_mono M k w bs (insert k' visited) ((k', w ++ [b]) :: acc)
      refine ⟨Finset.Subset.trans (Finset.subset_insert k' visited) hih.1, ?_,
        hih.2.2.1, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · right
          rw [← hk'_eq]
          exact hih.1 (Finset.mem_insert_self _ _)
        · exact hih.2.1 c hc'
      · intro k₂ hk₂
        rcases hih.2.2.2.1 k₂ hk₂ with hmem_ins | hex
        · rcases Finset.mem_insert.mp hmem_ins with rfl | hmem_vis
          · exact Or.inr ⟨(k', w ++ [b]), hmono.2.1 _ (List.mem_cons_self ..), rfl⟩
          · exact Or.inl hmem_vis
        · exact Or.inr hex
      · have hcard : (insert k' visited).card = visited.card + 1 :=
          Finset.card_insert_of_notMem hskip.2
        have hlen : ((k', w ++ [b]) :: acc).length = acc.length + 1 := rfl
        have hsum := hih.2.2.2.2
        omega

/-- Expand an entire BFS frontier layer over alphabet list `syms`. -/
private def bfsExpandLayer (syms : List α) :
    List (CloudKey M × List α) → Finset (CloudKey M) → List (CloudKey M × List α) →
    Finset (CloudKey M) × List (CloudKey M × List α)
  | [], visited, acc => (visited, acc)
  | (k, w) :: rest, visited, acc =>
    let res := bfsExpandOne M k w syms visited acc
    bfsExpandLayer syms rest res.1 res.2

private theorem bfsExpandLayer_mono (syms : List α)
    (frontier : List (CloudKey M × List α)) (visited : Finset (CloudKey M))
    (acc : List (CloudKey M × List α)) :
    let res := bfsExpandLayer M syms frontier visited acc
    visited ⊆ res.1 ∧
    (∀ p ∈ acc, p ∈ res.2) ∧
    (∀ p ∈ res.2, p ∈ acc ∨ (p.1 ∈ res.1 ∧ p.1 ∉ visited)) := by
  induction frontier generalizing visited acc with
  | nil => exact ⟨Finset.Subset.refl _, fun _ hp ↦ hp, fun _ hp ↦ Or.inl hp⟩
  | cons kw rest ih =>
    rcases kw with ⟨k, w⟩
    simp only [bfsExpandLayer]
    have h1 := bfsExpandOne_mono M k w syms visited acc
    set r1 := bfsExpandOne M k w syms visited acc
    have h2 := ih r1.1 r1.2
    refine ⟨Finset.Subset.trans h1.1 h2.1, fun p hp ↦ h2.2.1 p (h1.2.1 p hp), fun p hp ↦ ?_⟩
    rcases h2.2.2 p hp with hr1 | ⟨hin, hnotr1⟩
    · rcases h1.2.2 p hr1 with hacc | ⟨hin1, hnotv⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨h2.1 hin1, hnotv⟩
    · exact Or.inr ⟨hin, fun hv ↦ hnotr1 (h1.1 hv)⟩

private theorem bfsExpandLayer_spec (syms : List α) (d : ℕ)
    (frontier : List (CloudKey M × List α)) (visited : Finset (CloudKey M))
    (acc : List (CloudKey M × List α))
    (hf : ∀ p ∈ frontier, p.2.length = d ∧ cloudKey M (runCloud M p.2) = p.1)
    (hacc_sub : ∀ p ∈ acc, p.1 ∈ visited)
    (hacc_len : ∀ p ∈ acc, p.2.length = d + 1)
    (hacc_key : ∀ p ∈ acc, cloudKey M (runCloud M p.2) = p.1)
    (hacc_ne : ∀ p ∈ acc, ¬ keyIsEmpty M p.1) :
    let res := bfsExpandLayer M syms frontier visited acc
    visited ⊆ res.1 ∧
    (∀ p ∈ frontier, ∀ b ∈ syms, keyIsEmpty M (keyStep M p.1 b) ∨ keyStep M p.1 b ∈ res.1) ∧
    (∀ p ∈ res.2, p.1 ∈ res.1 ∧ p.2.length = d + 1 ∧
      cloudKey M (runCloud M p.2) = p.1 ∧ ¬ keyIsEmpty M p.1) ∧
    (∀ k' ∈ res.1, k' ∈ visited ∨ ∃ p ∈ res.2, p.1 = k') ∧
    res.1.card + acc.length = visited.card + res.2.length := by
  induction frontier generalizing visited acc with
  | nil =>
    refine ⟨Finset.Subset.refl _, fun _ h ↦ by simp at h, ?_, fun _ h ↦ Or.inl h, rfl⟩
    intro p hp
    exact ⟨hacc_sub p hp, hacc_len p hp, hacc_key p hp, hacc_ne p hp⟩
  | cons kw rest ih =>
    rcases kw with ⟨k, w⟩
    simp only [bfsExpandLayer]
    have hkw := hf (k, w) (List.mem_cons_self ..)
    have h1 := bfsExpandOne_spec M k w syms visited acc hacc_sub
      (fun p hp ↦ by rw [hacc_len p hp, hkw.1]) hacc_key hacc_ne hkw.2
    set r1 := bfsExpandOne M k w syms visited acc
    have h2 := ih r1.1 r1.2
      (fun p hp ↦ hf p (List.mem_cons_of_mem _ hp))
      (fun p hp ↦ (h1.2.2.1 p hp).1)
      (fun p hp ↦ by rw [(h1.2.2.1 p hp).2.1, hkw.1])
      (fun p hp ↦ (h1.2.2.1 p hp).2.2.1)
      (fun p hp ↦ (h1.2.2.1 p hp).2.2.2)
    have hmono2 := bfsExpandLayer_mono M syms rest r1.1 r1.2
    refine ⟨Finset.Subset.trans h1.1 h2.1, ?_, h2.2.2.1, ?_, ?_⟩
    · intro p hp b hb
      rcases List.mem_cons.mp hp with rfl | hp'
      · rcases h1.2.1 b hb with hemp | hmem
        · exact Or.inl hemp
        · exact Or.inr (h2.1 hmem)
      · exact h2.2.1 p hp' b hb
    · intro k' hk'
      rcases h2.2.2.2.1 k' hk' with hr1 | hex
      · rcases h1.2.2.2.1 k' hr1 with hvis | ⟨p, hp, rfl⟩
        · exact Or.inl hvis
        · exact Or.inr ⟨p, hmono2.2.1 p hp, rfl⟩
      · exact Or.inr hex
    · have hs1 := h1.2.2.2.2
      have hs2 := h2.2.2.2.2
      omega

/-- Breadth-first search loop over quotient keys, terminating by strict increase of `visited.card`
within the finite space of `6 ^ |Q^+|` keys. -/
private def bfsLoop (syms : List α) (visited : Finset (CloudKey M))
    (frontier : List (CloudKey M × List α)) (expanded : ℕ) : BFSResult α M :=
  let next := bfsExpandLayer M syms frontier visited []
  let expanded' := expanded + frontier.length
  match findCertified M next.2 with
  | some w => ⟨some w, next.1, expanded'⟩
  | none =>
    match hnext : next.2 with
    | [] => ⟨none, next.1, expanded'⟩
    | p :: _ =>
      have hlt : visited.card < next.1.card := by
        have hmono := bfsExpandLayer_mono M syms frontier visited []
        have hp_mem : p ∈ next.2 := by rw [hnext]; exact List.mem_cons_self ..
        rcases hmono.2.2 p hp_mem with hnil | ⟨hin, hnotin⟩
        · simp at hnil
        · exact Finset.card_lt_card ⟨hmono.1, fun hsub ↦ hnotin (hsub hin)⟩
      have hle : next.1.card ≤ Fintype.card (CloudKey M) := Finset.card_le_univ next.1
      have : Fintype.card (CloudKey M) - next.1.card <
          Fintype.card (CloudKey M) - visited.card := by omega
      bfsLoop syms next.1 next.2 expanded'
termination_by Fintype.card (CloudKey M) - visited.card

/-- **Theorem 2 (`thm:decision`, Decision procedure)**: breadth-first search over windows
deduplicated on quotient keys, starting from `initKey M`. -/
def bfsSearch (syms : List α) : BFSResult α M :=
  let k0 := initKey M
  if keyIsEmptyFin M k0 then
    ⟨none, ∅, 0⟩
  else
    bfsLoop M syms {k0} [(k0, [])] 0

/-- Loop invariant capturing soundness, completeness, minimum-length optimality, reachability of
retained keys, and exact expanded-key accounting of `bfsLoop`. -/
private structure BFSInv (d : ℕ) (visited : Finset (CloudKey M))
    (frontier : List (CloudKey M × List α)) (expanded : ℕ) : Prop where
  frontier_ok : ∀ p ∈ frontier,
    p.1 ∈ visited ∧ p.2.length = d ∧ cloudKey M (runCloud M p.2) = p.1 ∧ ¬ keyIsEmpty M p.1
  visited_reachable : ∀ k ∈ visited,
    ¬ keyIsEmpty M k ∧ ∃ w : List α, cloudKey M (runCloud M w) = k
  visited_complete : ∀ w : List α, w.length ≤ d →
    ¬ keyIsEmpty M (cloudKey M (runCloud M w)) → cloudKey M (runCloud M w) ∈ visited
  no_early_cert : ∀ w : List α, w.length ≤ d → ¬ keyIsCertified M (cloudKey M (runCloud M w))
  visited_not_cert : ∀ k ∈ visited, ¬ keyIsCertified M k
  closed_off_frontier : ∀ k ∈ visited,
    (∃ w : List α, (k, w) ∈ frontier) ∨
    ∀ b : α, keyIsEmpty M (keyStep M k b) ∨ keyStep M k b ∈ visited
  expanded_eq : expanded + frontier.length = visited.card

private theorem bfsLoop_spec (syms : List α) (hsyms : ∀ b : α, b ∈ syms)
    (d : ℕ) (visited : Finset (CloudKey M)) (frontier : List (CloudKey M × List α))
    (expanded : ℕ) (hinv : BFSInv M d visited frontier expanded) :
    let res := bfsLoop M syms visited frontier expanded
    res.expandedKeys ≤ res.retainedKeys.card ∧
    (∀ W : List α, res.window = some W →
      (∃ o : ℕ, ModelCertifies M W o) ∧
      ∀ W' : List α, ∀ o' : ℕ, ModelCertifies M W' o' → W.length ≤ W'.length) ∧
    (res.window = none →
      ¬ ModelAdmitsWindow M ∧
      ∀ k : CloudKey M, k ∈ res.retainedKeys ↔
        ¬ keyIsEmpty M k ∧ ∃ w : List α, cloudKey M (runCloud M w) = k) := by
  induction hrem : Fintype.card (CloudKey M) - visited.card using Nat.strong_induction_on
      generalizing d visited frontier expanded with
  | _ rem ih =>
    rw [bfsLoop]
    set next := bfsExpandLayer M syms frontier visited []
    have hlayer := bfsExpandLayer_spec M syms d frontier visited []
      (fun p hp ↦ ⟨(hinv.frontier_ok p hp).2.1, (hinv.frontier_ok p hp).2.2.1⟩)
      (fun _ h ↦ by simp at h)
      (fun _ h ↦ by simp at h)
      (fun _ h ↦ by simp at h)
      (fun _ h ↦ by simp at h)
    have hcard_eq : next.1.card = visited.card + next.2.length := by
      have h := hlayer.2.2.2.2
      simp only [List.length_nil, Nat.add_zero] at h
      exact h
    have hexp_le : expanded + frontier.length ≤ next.1.card := by
      have := hinv.expanded_eq
      omega
    have hnext_reach : ∀ k ∈ next.1,
        ¬ keyIsEmpty M k ∧ ∃ w : List α, cloudKey M (runCloud M w) = k := by
      intro k hk
      rcases hlayer.2.2.2.1 k hk with hvis | ⟨p, hp, rfl⟩
      · exact hinv.visited_reachable k hvis
      · exact ⟨(hlayer.2.2.1 p hp).2.2.2, p.2, (hlayer.2.2.1 p hp).2.2.1⟩
    have hvis_closed : ∀ k ∈ visited, ∀ b : α,
        keyIsEmpty M (keyStep M k b) ∨ keyStep M k b ∈ next.1 := by
      intro k hk b
      rcases hinv.closed_off_frontier k hk with ⟨w, hkw⟩ | hcl
      · exact hlayer.2.1 (k, w) hkw b (hsyms b)
      · rcases hcl b with hemp | hmem
        · exact Or.inl hemp
        · exact Or.inr (hlayer.1 hmem)
    have hcomplete_succ : ∀ w : List α, w.length ≤ d + 1 →
        ¬ keyIsEmpty M (cloudKey M (runCloud M w)) → cloudKey M (runCloud M w) ∈ next.1 := by
      intro w hlen hne
      rcases Nat.lt_or_eq_of_le hlen with hlt | heq
      · exact hlayer.1 (hinv.visited_complete w (by omega) hne)
      · cases w using List.reverseRecOn with
        | nil => simp at heq
        | append_singleton u b =>
          have hulen : u.length = d := by simp at heq; omega
          have hune : ¬ keyIsEmpty M (cloudKey M (runCloud M u)) := by
            intro huemp
            have hu_empty : runCloud M u = ∅ :=
              (keyIsEmpty_cloudKey_iff (allLive_runCloud' M u)).mp huemp
            have hstep_empty : runCloud M (u ++ [b]) = ∅ := by
              rw [runCloud_append_singleton, hu_empty, cloudStep_empty]
            exact hne ((keyIsEmpty_cloudKey_iff (allLive_runCloud' M (u ++ [b]))).mpr hstep_empty)
          have hu_vis : cloudKey M (runCloud M u) ∈ visited :=
            hinv.visited_complete u (by omega) hune
          have hstep_eq : cloudKey M (runCloud M (u ++ [b])) =
              keyStep M (cloudKey M (runCloud M u)) b := by
            rw [runCloud_append_singleton,
              cloudKey_cloudStep (singleOccupancy_runCloud M u)
                (noInWindowAtStart_runCloud M u) (boundedOrigins_runCloud M u)]
          rw [hstep_eq] at hne ⊢
          rcases hvis_closed _ hu_vis b with hemp | hmem
          · exact absurd hemp hne
          · exact hmem
    cases hfc : findCertified M next.2 with
    | some W =>
      simp only
      obtain ⟨k, hmem, hcert⟩ := findCertified_eq_some M hfc
      obtain ⟨_, hWlen, hWkey, _⟩ := hlayer.2.2.1 (k, W) hmem
      dsimp only at hWlen hWkey
      refine ⟨hexp_le, ?_, fun h ↦ by simp at h⟩
      intro W₀ hW₀
      injection hW₀ with hWeq
      subst hWeq
      refine ⟨(keyIsCertified_runCloud_iff M W).mp (hWkey.symm ▸ hcert), ?_⟩
      intro W' o' hcert'
      have hkc' : keyIsCertified M (cloudKey M (runCloud M W')) :=
        (keyIsCertified_runCloud_iff M W').mpr ⟨o', hcert'⟩
      by_contra hlt
      push Not at hlt
      exact hinv.no_early_cert W' (by omega) hkc'
    | none =>
      simp only
      have hnone := findCertified_eq_none M hfc
      have hnext_not_cert : ∀ k ∈ next.1, ¬ keyIsCertified M k := by
        intro k hk
        rcases hlayer.2.2.2.1 k hk with hvis | ⟨p, hp, rfl⟩
        · exact hinv.visited_not_cert k hvis
        · exact hnone p hp
      cases hnext2 : next.2 with
      | nil =>
        refine ⟨hexp_le, fun _ h ↦ by simp at h, fun _ ↦ ?_⟩
        have hnext_closed : ∀ k ∈ next.1, ∀ b : α,
            keyIsEmpty M (keyStep M k b) ∨ keyStep M k b ∈ next.1 := by
          intro k hk b
          rcases hlayer.2.2.2.1 k hk with hvis | ⟨p, hp, _⟩
          · exact hvis_closed k hvis b
          · rw [hnext2] at hp; simp at hp
        have hall_reached : ∀ w : List α,
            keyIsEmpty M (cloudKey M (runCloud M w)) ∨ cloudKey M (runCloud M w) ∈ next.1 := by
          intro w
          induction w using List.reverseRecOn with
          | nil =>
            by_cases hemp : keyIsEmpty M (cloudKey M (runCloud M []))
            · exact Or.inl hemp
            · exact Or.inr (hcomplete_succ [] (Nat.zero_le _) hemp)
          | append_singleton u b ihu =>
            have hstep_eq : cloudKey M (runCloud M (u ++ [b])) =
                keyStep M (cloudKey M (runCloud M u)) b := by
              rw [runCloud_append_singleton,
                cloudKey_cloudStep (singleOccupancy_runCloud M u)
                  (noInWindowAtStart_runCloud M u) (boundedOrigins_runCloud M u)]
            rw [hstep_eq]
            rcases ihu with huemp | humem
            · exact Or.inl (keyIsEmpty_keyStep_of_keyIsEmpty huemp b)
            · exact hnext_closed _ humem b
        refine ⟨?_, fun k ↦ ⟨hnext_reach k, ?_⟩⟩
        · rw [modelAdmitsWindow_iff]
          rintro ⟨W, o, hcert⟩
          have hkc : keyIsCertified M (cloudKey M (runCloud M W)) :=
            (keyIsCertified_runCloud_iff M W).mpr ⟨o, hcert⟩
          rcases hall_reached W with hemp | hmem
          · exact not_keyIsCertified_of_keyIsEmpty hemp hkc
          · exact hnext_not_cert _ hmem hkc
        · rintro ⟨hne, w, rfl⟩
          rcases hall_reached w with hemp | hmem
          · exact absurd hemp hne
          · exact hmem
      | cons p rest =>
        have hlt_card : visited.card < next.1.card := by
          rw [hcard_eq, hnext2, List.length_cons]
          omega
        have hle_univ : next.1.card ≤ Fintype.card (CloudKey M) := Finset.card_le_univ next.1
        have hrem_lt : Fintype.card (CloudKey M) - next.1.card < rem := by omega
        have hinv' : BFSInv M (d + 1) next.1 next.2 (expanded + frontier.length) := by
          refine ⟨hlayer.2.2.1, hnext_reach, hcomplete_succ, ?_, hnext_not_cert, ?_, ?_⟩
          · intro w hlen hcert
            have hne : ¬ keyIsEmpty M (cloudKey M (runCloud M w)) := fun hemp ↦
              not_keyIsCertified_of_keyIsEmpty hemp hcert
            exact hnext_not_cert _ (hcomplete_succ w hlen hne) hcert
          · intro k hk
            rcases hlayer.2.2.2.1 k hk with hvis | ⟨p', hp', rfl⟩
            · exact Or.inr (hvis_closed k hvis)
            · exact Or.inl ⟨p'.2, hp'⟩
          · have := hinv.expanded_eq
            omega
        have hrec := ih _ hrem_lt (d + 1) next.1 next.2 (expanded + frontier.length) hinv' rfl
        simpa [hnext2] using hrec

private theorem bfsSearch_spec (syms : List α) (hsyms : ∀ b : α, b ∈ syms) :
    let res := bfsSearch M syms
    res.expandedKeys ≤ res.retainedKeys.card ∧
    (∀ W : List α, res.window = some W →
      (∃ o : ℕ, ModelCertifies M W o) ∧
      ∀ W' : List α, ∀ o' : ℕ, ModelCertifies M W' o' → W.length ≤ W'.length) ∧
    (res.window = none →
      ¬ ModelAdmitsWindow M ∧
      ∀ k : CloudKey M, k ∈ res.retainedKeys ↔
        ¬ keyIsEmpty M k ∧ ∃ w : List α, cloudKey M (runCloud M w) = k) := by
  unfold bfsSearch
  by_cases hemp : keyIsEmptyFin M (initKey M) = true
  · simp only [hemp, ↓reduceIte]
    have hlive_empty : IsEmpty (LiveState M) :=
      (keyIsEmpty_initKey_iff M).mp ((keyIsEmptyFin_eq_true_iff M (initKey M)).mp hemp)
    refine ⟨le_refl 0, fun _ h ↦ by simp at h, fun _ ↦ ⟨?_, fun k ↦ ?_⟩⟩
    · rw [modelAdmitsWindow_iff]
      rintro ⟨W, o, hcert⟩
      rw [modelCertifies_iff] at hcert
      obtain ⟨p, hp⟩ := hcert.2.2.1
      exact hlive_empty.false ⟨p.1, allLive_runCloud M W p hp⟩
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hne
      exfalso
      exact hne (keyIsEmpty_iff.mpr fun q ↦ (hlive_empty.false q).elim)
  · have hne : ¬ keyIsEmpty M (initKey M) := fun h ↦
      hemp ((keyIsEmptyFin_eq_true_iff M (initKey M)).mpr h)
    have hfalse : keyIsEmptyFin M (initKey M) = false := Bool.eq_false_iff.mpr hemp
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hinv0 : BFSInv M 0 {initKey M} [(initKey M, [])] 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨Finset.mem_singleton_self _, rfl, by rw [runCloud_nil, cloudKey_initCloud], hne⟩
      · intro k hk
        rw [Finset.mem_singleton.mp hk]
        exact ⟨hne, [], by rw [runCloud_nil, cloudKey_initCloud]⟩
      · intro w hlen _
        have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hw
        rw [runCloud_nil, cloudKey_initCloud]
        exact Finset.mem_singleton_self _
      · intro w hlen
        have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hw
        rw [runCloud_nil, cloudKey_initCloud]
        exact not_keyIsCertified_initKey M
      · intro k hk
        rw [Finset.mem_singleton.mp hk]
        exact not_keyIsCertified_initKey M
      · intro k hk
        rw [Finset.mem_singleton.mp hk]
        exact Or.inl ⟨[], List.mem_singleton_self _⟩
      · simp
    exact bfsLoop_spec M syms hsyms 0 {initKey M} [(initKey M, [])] 0 hinv0

/-- **Theorem 2 (`thm:decision`, positive correctness & minimum length)**: whenever `bfsSearch`
returns `some W`, the model certifies `(W, o)` for some origin `o < W.length` and `W.length` is the
minimum length among all model-certified windows. -/
theorem bfsSearch_some_spec (syms : List α) (hsyms : ∀ b : α, b ∈ syms) {W : List α}
    (h : (bfsSearch M syms).window = some W) :
    (∃ o : ℕ, ModelCertifies M W o) ∧
    ∀ W' : List α, ∀ o' : ℕ, ModelCertifies M W' o' → W.length ≤ W'.length :=
  (bfsSearch_spec M syms hsyms).2.1 W h

/-- **Theorem 2 (`thm:decision`, completeness / exhaustion)**: `bfsSearch` returns `none` if and
only if the model certifies no window at any length. -/
theorem bfsSearch_none_iff (syms : List α) (hsyms : ∀ b : α, b ∈ syms) :
    (bfsSearch M syms).window = none ↔ ¬ ModelAdmitsWindow M := by
  constructor
  · exact fun h ↦ ((bfsSearch_spec M syms hsyms).2.2 h).1
  · intro hno
    cases hres : (bfsSearch M syms).window with
    | none => rfl
    | some W =>
      obtain ⟨o, hcert⟩ := (bfsSearch_some_spec M syms hsyms hres).1
      exact absurd (modelAdmitsWindow_iff.mpr ⟨W, o, hcert⟩) hno

/-- When `bfsSearch` exhausts the quotient (`window = none`), its retained keys are precisely all
non-empty reachable quotient keys. -/
theorem mem_bfsSearch_retainedKeys_of_none (syms : List α) (hsyms : ∀ b : α, b ∈ syms)
    (hnone : (bfsSearch M syms).window = none) (k : CloudKey M) :
    k ∈ (bfsSearch M syms).retainedKeys ↔
      ¬ keyIsEmpty M k ∧ ∃ w : List α, cloudKey M (runCloud M w) = k :=
  ((bfsSearch_spec M syms hsyms).2.2 hnone).2 k

/-- **Theorem 2 (`thm:decision`, retained-key bound)**: at most $6^{|Q^+|}$ keys are ever retained
and at most $6^{|Q^+|}$ keys are ever expanded. -/
theorem bfsSearch_retainedKeys_le (syms : List α) (hsyms : ∀ b : α, b ∈ syms) :
    (bfsSearch M syms).retainedKeys.card ≤ 6 ^ Fintype.card (LiveState M) ∧
    (bfsSearch M syms).expandedKeys ≤ 6 ^ Fintype.card (LiveState M) := by
  have hcard : (bfsSearch M syms).retainedKeys.card ≤ 6 ^ Fintype.card (LiveState M) := by
    rw [← card_cloudKey M]
    exact Finset.card_le_univ (bfsSearch M syms).retainedKeys
  exact ⟨hcard, le_trans (bfsSearch_spec M syms hsyms).1 hcard⟩

/-- **Theorem 2 (`thm:decision`, time and space work bounds)**: for any finite alphabet enumerated
without duplicates by `syms`, total successor expansions are at most $|\alpha| \cdot 6^{|Q^+|}$,
total live-state transitions processed are at most $|\alpha| \cdot |Q^+| \cdot 6^{|Q^+|}$, and
total stored key entries are at most $|Q^+| \cdot 6^{|Q^+|}$. -/
theorem bfsSearch_work_bounds [Fintype α] (syms : List α) (hsyms : ∀ b : α, b ∈ syms)
    (hnodup : syms.Nodup) :
    (bfsSearch M syms).expandedKeys * syms.length ≤
      Fintype.card α * 6 ^ Fintype.card (LiveState M) ∧
    (bfsSearch M syms).expandedKeys * syms.length * Fintype.card (LiveState M) ≤
      Fintype.card α * Fintype.card (LiveState M) * 6 ^ Fintype.card (LiveState M) ∧
    (bfsSearch M syms).retainedKeys.card * Fintype.card (LiveState M) ≤
      Fintype.card (LiveState M) * 6 ^ Fintype.card (LiveState M) := by
  classical
  have hlen : syms.length = Fintype.card α := by
    have hfin : syms.toFinset = Finset.univ := by
      ext b
      simp [hsyms b]
    rw [← List.toFinset_card_of_nodup hnodup, hfin, Finset.card_univ]
  obtain ⟨hret, hexp⟩ := bfsSearch_retainedKeys_le M syms hsyms
  have h1 : (bfsSearch M syms).expandedKeys * syms.length ≤
      Fintype.card α * 6 ^ Fintype.card (LiveState M) := by
    rw [hlen, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hexp
  refine ⟨h1, ?_, ?_⟩
  · calc
      (bfsSearch M syms).expandedKeys * syms.length * Fintype.card (LiveState M)
          ≤ (Fintype.card α * 6 ^ Fintype.card (LiveState M)) * Fintype.card (LiveState M) :=
            Nat.mul_le_mul_right _ h1
      _ = Fintype.card α * Fintype.card (LiveState M) * 6 ^ Fintype.card (LiveState M) := by
            rw [Nat.mul_assoc, Nat.mul_comm (6 ^ _) _, ← Nat.mul_assoc]
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hret

/-- Computable decision procedure for `ModelAdmitsWindow M` from `bfsSearch`. -/
def decideModelAdmitsWindow (syms : List α) (hsyms : ∀ b : α, b ∈ syms) :
    Decidable (ModelAdmitsWindow M) :=
  match h : (bfsSearch M syms).window with
  | some W =>
    isTrue (by
      obtain ⟨o, hcert⟩ := (bfsSearch_some_spec M syms hsyms h).1
      exact modelAdmitsWindow_iff.mpr ⟨W, o, hcert⟩)
  | none =>
    isFalse ((bfsSearch_none_iff M syms hsyms).mp h)

end BFSEngine

/-- **Theorem 2 (`thm:decision`, byte-alphabet 256 specialization)**: over the 256-byte alphabet
`Fin 256`, `bfsSearch` expands at most $256 \cdot 6^{|Q^+|}$ successors, processes at most
$256 \cdot |Q^+| \cdot 6^{|Q^+|}$ live-state transitions, and stores at most
$|Q^+| \cdot 6^{|Q^+|}$ key entries. -/
theorem bfsSearch_byte_bounds (M : DFA (Fin 256) σ) [Fintype (LiveState M)] [DecidableEq σ]
    [DecidablePred (· ∈ M.accept)] [Decidable (IsReentrant M)] [Decidable (IsLive M M.start)] :
    let res := bfsSearch M (List.finRange 256)
    res.retainedKeys.card ≤ 6 ^ Fintype.card (LiveState M) ∧
    res.expandedKeys * 256 ≤ 256 * 6 ^ Fintype.card (LiveState M) ∧
    res.expandedKeys * 256 * Fintype.card (LiveState M) ≤
      256 * Fintype.card (LiveState M) * 6 ^ Fintype.card (LiveState M) ∧
    res.retainedKeys.card * Fintype.card (LiveState M) ≤
      Fintype.card (LiveState M) * 6 ^ Fintype.card (LiveState M) := by
  have hsyms : ∀ b : Fin 256, b ∈ List.finRange 256 := List.mem_finRange
  have hnodup : (List.finRange 256).Nodup := List.nodup_finRange 256
  have hwork := bfsSearch_work_bounds M (List.finRange 256) hsyms hnodup
  have hret := (bfsSearch_retainedKeys_le M (List.finRange 256) hsyms).1
  simp only [List.length_finRange, Fintype.card_fin] at hwork
  exact ⟨hret, hwork.1, hwork.2.1, hwork.2.2⟩

end Papers.arxiv_2608_09761

end
