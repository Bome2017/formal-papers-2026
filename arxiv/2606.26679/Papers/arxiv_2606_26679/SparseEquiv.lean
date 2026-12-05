module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.SparseCountingSet

import Mathlib.Tactic.Linarith

/-!
# Equivalence of Standard and Sparse Counting-Sets (Lemma 3)

This module proves Lemma 3 (`lemma:sparse-counting-set`, `main.tex:1118-1140`) of Martin Berglund,
Brink van der Merwe, and Sicheol Sung, *Efficient Regex Matching with Sparse Counting-Sets*
(`arXiv:2606.26679`) via the exact three-case sandwich invariant `CountingSet.Covers`.

## Main definitions

- `CountingSet.Covers`: inductive three-case sandwich invariant relating standard and sparse
  counting-sets across `inc`, `add₁`/`sparseAdd₁`, and `merge`/`sparseMerge`.
- `CountingSet.ParallelCountingPair`: parallel execution relation of standard and sparse
  counting-set operations from `init l h`.

## Main results

- `CountingSet.Covers.inc`, `CountingSet.Covers.addOne_sparseAddOne`,
  `CountingSet.Covers.merge_sparseMerge`, `CountingSet.Covers.check_eq`,
  `CountingSet.Covers.nonempty_iff`: closure and semantic consequences of `Covers`.
- `CountingSet.lemma_sparse_counting_set`: Lemma 3 (`main.tex:1118-1140`).
-/

public section

namespace Papers.arxiv_2606_26679

namespace CountingSet

/-- Three-case sandwich invariant relating a standard counting-set `s` and its sparse counterpart
`s'`: `s` and `s'` share `(offset, low, high)`, `N_{s'} ⊆ N_s`, and every `v ∈ N_s` either lies
in `N_{s'}`, has a smaller witness `a ∈ N_{s'}` already satisfying `l ≤ a < v`, or is sandwiched
between `a < v < b` in `N_{s'}` with `b - a ≤ k`. -/
@[expose]
def Covers (s s' : CountingSet) : Prop :=
  s.offset = s'.offset ∧ s.low = s'.low ∧ s.high = s'.high ∧
  s'.repSet ⊆ s.repSet ∧
  ∀ v ∈ s.repSet,
    v ∈ s'.repSet ∨
    (∃ a ∈ s'.repSet, s.low ≤ a ∧ a < v) ∨
    (∃ a ∈ s'.repSet, ∃ b ∈ s'.repSet, a < v ∧ v < b ∧ ((b - a : ℕ) : ℕ∞) ≤ gap s.low s.high)

theorem Covers.refl (s : CountingSet) : Covers s s :=
  ⟨rfl, rfl, rfl, subset_rfl, fun _ hv ↦ Or.inl hv⟩

/-- Removing a single element `x` sandwiched between `x₁ < x < x₂` with `x₂ - x₁ ≤ k`
unconditionally preserves `Covers`. -/
private theorem covers_of_remove_sandwiched {s s' s'' : CountingSet}
    (hc : Covers s s')
    (ho : s''.offset = s'.offset) (hl : s''.low = s'.low) (hh : s''.high = s'.high)
    {x x₁ x₂ : ℕ}
    (hsub : s''.repSet ⊆ s'.repSet)
    (hkeep : ∀ y ∈ s'.repSet, y ≠ x → y ∈ s''.repSet)
    (hx₁ : x₁ ∈ s''.repSet) (hx₂ : x₂ ∈ s''.repSet)
    (hlt₁ : x₁ < x) (hlt₂ : x < x₂) (hgap : ((x₂ - x₁ : ℕ) : ℕ∞) ≤ gap s.low s.high) :
    Covers s s'' := by
  refine ⟨hc.1.trans ho.symm, hc.2.1.trans hl.symm, hc.2.2.1.trans hh.symm,
    hsub.trans hc.2.2.2.1, fun v hv ↦ ?_⟩
  rcases hc.2.2.2.2 v hv with hv' | ⟨a, ha, hla, hav⟩ | ⟨a, ha, b, hb, hav, hvb, hba⟩
  · by_cases hvx : v = x
    · subst hvx
      exact Or.inr (Or.inr ⟨x₁, hx₁, x₂, hx₂, hlt₁, hlt₂, hgap⟩)
    · exact Or.inl (hkeep v hv' hvx)
  · by_cases hax : a = x
    · subst hax
      rcases lt_trichotomy x₂ v with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨x₂, hx₂, by omega, hlt⟩)
      · exact Or.inl hx₂
      · exact Or.inr (Or.inr ⟨x₁, hx₁, x₂, hx₂, by omega, hgt, hgap⟩)
    · exact Or.inr (Or.inl ⟨a, hkeep a ha hax, hla, hav⟩)
  · by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := by omega
      have hb'' : b ∈ s''.repSet := hkeep b hb hbx
      rcases lt_trichotomy x₂ v with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨x₂, hx₂, b, hb'', hlt, hvb,
          le_trans (by exact_mod_cast (show b - x₂ ≤ b - a by omega)) hba⟩)
      · exact Or.inl hx₂
      · exact Or.inr (Or.inr ⟨x₁, hx₁, x₂, hx₂, by omega, hgt, hgap⟩)
    · by_cases hbx : b = x
      · subst hbx
        have ha'' : a ∈ s''.repSet := hkeep a ha hax
        rcases lt_trichotomy v x₁ with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨a, ha'', x₁, hx₁, hav, hlt,
            le_trans (by exact_mod_cast (show x₁ - a ≤ b - a by omega)) hba⟩)
        · exact Or.inl hx₁
        · exact Or.inr (Or.inr ⟨x₁, hx₁, x₂, hx₂, hgt, by omega, hgap⟩)
      · exact Or.inr (Or.inr ⟨a, hkeep a ha hax, b, hkeep b hb hbx, hav, hvb, hba⟩)

theorem Covers.inc {s s' : CountingSet} (hwf : s.WellFormed) (hwf' : s'.WellFormed)
    (hc : Covers s s') : Covers s.inc s'.inc := by
  have hr := inc_repSet hwf
  have hr' := inc_repSet hwf'
  refine ⟨by simp [inc_offset, hc.1], hc.2.1, hc.2.2.1, ?_, ?_⟩
  · intro n hn
    rw [hr'] at hn; rw [hr]
    obtain ⟨m, hm, rfl, hhi⟩ := hn
    exact ⟨m, hc.2.2.2.1 hm, rfl, hc.2.2.1 ▸ hhi⟩
  · intro n hn
    rw [hr] at hn
    obtain ⟨v, hv, rfl, hnhi⟩ := hn
    have hlow : s.inc.low = s.low := rfl
    have hhigh : s.inc.high = s.high := rfl
    rw [hlow, hhigh]
    rcases hc.2.2.2.2 v hv with hv' | ⟨a, ha, hla, hav⟩ | ⟨a, ha, b, hb, hav, hvb, hba⟩
    · left
      rw [hr']
      exact ⟨v, hv', rfl, hc.2.2.1 ▸ hnhi⟩
    · right; left
      have ha_inc : a + 1 ∈ s'.inc.repSet := by
        rw [hr']
        exact ⟨a, ha, rfl, le_trans (by exact_mod_cast (show a + 1 ≤ v + 1 by omega))
          (hc.2.2.1 ▸ hnhi)⟩
      exact ⟨a + 1, ha_inc, by omega, by omega⟩
    · have ha_inc : a + 1 ∈ s'.inc.repSet := by
        rw [hr']
        exact ⟨a, ha, rfl, le_trans (by exact_mod_cast (show a + 1 ≤ v + 1 by omega))
          (hc.2.2.1 ▸ hnhi)⟩
      by_cases hb_le : ((b + 1 : ℕ) : ℕ∞) ≤ s.high
      · right; right
        have hb_inc : b + 1 ∈ s'.inc.repSet := by
          rw [hr']
          exact ⟨b, hb, rfl, hc.2.2.1 ▸ hb_le⟩
        refine ⟨a + 1, ha_inc, b + 1, hb_inc, by omega, by omega, ?_⟩
        rwa [show b + 1 - (a + 1) = b - a by omega]
      · right; left
        cases hh : s.high with
        | top => exact absurd le_top (hh ▸ hb_le)
        | coe H =>
          rw [hh] at hb_le
          have hbH : H < b + 1 := by
            have : ¬ (b + 1 ≤ H) := fun h ↦ hb_le (by exact_mod_cast h)
            omega
          rw [hh, gap_coe] at hba
          have hba' : b - a ≤ H - s.low + 1 := by exact_mod_cast hba
          have hlH : s.low ≤ H := by
            have := hwf.1; rw [hh] at this; exact_mod_cast this
          exact ⟨a + 1, ha_inc, by omega, by omega⟩

theorem Covers.addOne_sparseAddOne {s s' : CountingSet}
    (hwf' : s'.WellFormed) (hp : s.PosValues) (hp' : s'.PosValues)
    (h1 : (1 : ℕ∞) ≤ s'.high) (hc : Covers s s') :
    Covers s.addOne s'.sparseAddOne := by
  have hc_add : Covers s.addOne s'.addOne := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_⟩
    · rw [addOne_repSet hp, addOne_repSet hp']
      exact Set.union_subset_union_left _ hc.2.2.2.1
    · intro v hv
      rw [addOne_repSet hp] at hv
      rw [addOne_repSet hp']
      rcases hv with hv | rfl
      · rcases hc.2.2.2.2 v hv with hv' | ⟨a, ha, hla, hav⟩ | ⟨a, ha, b, hb, hav, hvb, hba⟩
        · exact Or.inl (Or.inl hv')
        · exact Or.inr (Or.inl ⟨a, Or.inl ha, hla, hav⟩)
        · exact Or.inr (Or.inr ⟨a, Or.inl ha, b, Or.inl hb, hav, hvb, hba⟩)
      · exact Or.inl (Or.inr rfl)
  have hwf_a := addOne_wellFormed hwf' hp' h1
  have hsp_eq : s'.sparseAddOne =
      ⟨s'.addOne.offset,
       match s'.addOne.list with
       | a :: b :: c :: rest =>
         if ((a - c : ℕ) : ℕ∞) ≤ gap s'.low s'.high then a :: c :: rest else a :: b :: c :: rest
       | xs => xs,
       s'.addOne.low, s'.addOne.high⟩ :=
    CountingSet.ext (sparseAddOne_offset s') (sparseAddOne_list_eq s')
      (sparseAddOne_low s') (sparseAddOne_high s')
  rw [hsp_eq]
  cases hl : s'.addOne.list with
  | nil =>
    have heq : (⟨s'.addOne.offset, [], s'.addOne.low, s'.addOne.high⟩ : CountingSet) =
        s'.addOne := CountingSet.ext rfl hl.symm rfl rfl
    rw [heq]; exact hc_add
  | cons a tl =>
    cases tl with
    | nil =>
      have heq : (⟨s'.addOne.offset, [a], s'.addOne.low, s'.addOne.high⟩ : CountingSet) =
          s'.addOne := CountingSet.ext rfl hl.symm rfl rfl
      rw [heq]; exact hc_add
    | cons b tl2 =>
      cases tl2 with
      | nil =>
        have heq : (⟨s'.addOne.offset, [a, b], s'.addOne.low, s'.addOne.high⟩ : CountingSet) =
            s'.addOne := CountingSet.ext rfl hl.symm rfl rfl
        rw [heq]; exact hc_add
      | cons c rest =>
        dsimp only
        split_ifs with hle
        · have hchain : (a :: b :: c :: rest).IsChain (· > ·) := hl ▸ hwf_a.2.1
          have hab : b < a := head_ge_of_isChain hchain (by simp)
          have hbc : c < b := head_ge_of_isChain hchain.tail (by simp)
          have hao : a ≤ s'.addOne.offset := (hwf_a.2.2 a (by simp [hl])).1
          have hbo : b ≤ s'.addOne.offset := (hwf_a.2.2 b (by simp [hl])).1
          have hco : c ≤ s'.addOne.offset := (hwf_a.2.2 c (by simp [hl])).1
          refine covers_of_remove_sandwiched hc_add rfl rfl rfl
            (x := s'.addOne.offset - b) (x₁ := s'.addOne.offset - a) (x₂ := s'.addOne.offset - c)
            ?_ ?_ ?_ ?_ (by omega) (by omega) ?_
          · rintro y ⟨z, hz, hzo, rfl⟩
            refine ⟨z, ?_, hzo, rfl⟩
            rw [hl]
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
          · rintro y ⟨z, hz, hzo, rfl⟩ hyne
            rw [hl] at hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨z, List.mem_cons_self, hzo, rfl⟩
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact absurd rfl hyne
              · exact ⟨z, List.mem_cons_of_mem _ hz, hzo, rfl⟩
          · exact ⟨a, List.mem_cons_self, hao, rfl⟩
          · exact ⟨c, List.mem_cons_of_mem _ List.mem_cons_self, hco, rfl⟩
          · have hlow : s.addOne.low = s.low := rfl
            have hhigh : s.addOne.high = s.high := rfl
            rw [hlow, hhigh, hc.2.1, hc.2.2.1]
            rwa [show s'.addOne.offset - c - (s'.addOne.offset - a) = a - c by omega]
        · have heq : (⟨s'.addOne.offset, a :: b :: c :: rest, s'.addOne.low, s'.addOne.high⟩ :
              CountingSet) = s'.addOne := CountingSet.ext rfl hl.symm rfl rfl
          rw [heq]; exact hc_add

/-- Transitivity of `Covers`. -/
theorem Covers.trans {s₁ s₂ s₃ : CountingSet} (h₁₂ : Covers s₁ s₂) (h₂₃ : Covers s₂ s₃) :
    Covers s₁ s₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
    h₂₃.2.2.2.1.trans h₁₂.2.2.2.1, fun v hv ↦ ?_⟩
  have lift : ∀ u ∈ s₂.repSet,
      u ∈ s₃.repSet ∨
      (∃ a ∈ s₃.repSet, s₁.low ≤ a ∧ a < u) ∨
      (∃ a ∈ s₃.repSet, ∃ b ∈ s₃.repSet, a < u ∧ u < b ∧
        ((b - a : ℕ) : ℕ∞) ≤ gap s₁.low s₁.high) := fun u hu ↦ by
    rcases h₂₃.2.2.2.2 u hu with h | ⟨a, ha, hla, hau⟩ | ⟨a, ha, b, hb, hau, hub, hba⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ha, h₁₂.2.1.symm ▸ hla, hau⟩)
    · exact Or.inr (Or.inr ⟨a, ha, b, hb, hau, hub, h₁₂.2.1.symm ▸ h₁₂.2.2.1.symm ▸ hba⟩)
  rcases h₁₂.2.2.2.2 v hv with hv₂ | ⟨u, hu, hlu, huv⟩ | ⟨u, hu, w, hw, huv, hvw, hwu⟩
  · exact lift v hv₂
  · rcases lift u hu with hu₃ | ⟨u₁, hu₁, hlu₁, hu₁u⟩ | ⟨u₁, hu₁, u₂, hu₂, _, huu₂, hu₁₂⟩
    · exact Or.inr (Or.inl ⟨u, hu₃, hlu, huv⟩)
    · exact Or.inr (Or.inl ⟨u₁, hu₁, hlu₁, lt_trans hu₁u huv⟩)
    · rcases lt_trichotomy u₂ v with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨u₂, hu₂, by omega, hlt⟩)
      · exact Or.inl hu₂
      · exact Or.inr (Or.inr ⟨u₁, hu₁, u₂, hu₂, by omega, hgt, hu₁₂⟩)
  · rcases lift u hu with hu₃ | ⟨u₁, hu₁, hlu₁, hu₁u⟩ | ⟨u₁, hu₁, u₂, hu₂, _, huu₂, hu₁₂⟩
    · rcases lift w hw with hw₃ | ⟨w₁, hw₁, hlw₁, hw₁w⟩ | ⟨w₁, hw₁, w₂, hw₂, hw₁w, _, hw₁₂⟩
      · exact Or.inr (Or.inr ⟨u, hu₃, w, hw₃, huv, hvw, hwu⟩)
      · rcases lt_trichotomy w₁ v with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨w₁, hw₁, hlw₁, hlt⟩)
        · exact Or.inl hw₁
        · exact Or.inr (Or.inr ⟨u, hu₃, w₁, hw₁, huv, hgt,
            le_trans (by exact_mod_cast (show w₁ - u ≤ w - u by omega)) hwu⟩)
      · rcases lt_trichotomy v w₁ with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨u, hu₃, w₁, hw₁, huv, hlt,
            le_trans (by exact_mod_cast (show w₁ - u ≤ w - u by omega)) hwu⟩)
        · exact Or.inl hw₁
        · exact Or.inr (Or.inr ⟨w₁, hw₁, w₂, hw₂, hgt, by omega, hw₁₂⟩)
    · exact Or.inr (Or.inl ⟨u₁, hu₁, hlu₁, lt_trans hu₁u huv⟩)
    · rcases lt_trichotomy u₂ v with hlt | rfl | hgt
      · rcases lift w hw with hw₃ | ⟨w₁, hw₁, hlw₁, hw₁w⟩ | ⟨w₁, hw₁, w₂, hw₂, hw₁w, _, hw₁₂⟩
        · exact Or.inr (Or.inr ⟨u₂, hu₂, w, hw₃, hlt, hvw,
            le_trans (by exact_mod_cast (show w - u₂ ≤ w - u by omega)) hwu⟩)
        · rcases lt_trichotomy w₁ v with hlt' | rfl | hgt'
          · exact Or.inr (Or.inl ⟨w₁, hw₁, hlw₁, hlt'⟩)
          · exact Or.inl hw₁
          · exact Or.inr (Or.inr ⟨u₂, hu₂, w₁, hw₁, hlt, hgt',
              le_trans (by exact_mod_cast (show w₁ - u₂ ≤ w - u by omega)) hwu⟩)
        · rcases lt_trichotomy v w₁ with hlt' | rfl | hgt'
          · exact Or.inr (Or.inr ⟨u₂, hu₂, w₁, hw₁, hlt, hlt',
              le_trans (by exact_mod_cast (show w₁ - u₂ ≤ w - u by omega)) hwu⟩)
          · exact Or.inl hw₁
          · exact Or.inr (Or.inr ⟨w₁, hw₁, w₂, hw₂, hgt', by omega, hw₁₂⟩)
      · exact Or.inl hu₂
      · exact Or.inr (Or.inr ⟨u₁, hu₁, u₂, hu₂, by omega, hgt, hu₁₂⟩)

private theorem covers_sparsifyFull {s : CountingSet} {o l : ℕ} {h : ℕ∞} {xs : List ℕ}
    (hchain : xs.IsChain (· > ·)) (hle_o : ∀ x ∈ xs, x ≤ o)
    (hc : Covers s ⟨o, xs, l, h⟩) :
    Covers s ⟨o, sparsifyFull (gap l h) xs, l, h⟩ := by
  fun_induction sparsifyFull (gap l h) xs generalizing s with
  | case1 a b c rest hle ih =>
    have hab : b < a := head_ge_of_isChain hchain (by simp)
    have hbc : c < b := head_ge_of_isChain hchain.tail (by simp)
    have hao : a ≤ o := hle_o a (by simp)
    have hco : c ≤ o := hle_o c (by simp)
    have hc' : Covers s ⟨o, a :: c :: rest, l, h⟩ := by
      refine covers_of_remove_sandwiched hc rfl rfl rfl
        (x := o - b) (x₁ := o - a) (x₂ := o - c) ?_ ?_ ?_ ?_ (by omega) (by omega) ?_
      · rintro y ⟨z, hz, hzo, rfl⟩
        refine ⟨z, ?_, hzo, rfl⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
      · rintro y ⟨z, hz, hzo, rfl⟩ hyne
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨z, List.mem_cons_self, hzo, rfl⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact absurd rfl hyne
          · exact ⟨z, List.mem_cons_of_mem _ hz, hzo, rfl⟩
      · exact ⟨a, List.mem_cons_self, hao, rfl⟩
      · exact ⟨c, List.mem_cons_of_mem _ List.mem_cons_self, hco, rfl⟩
      · rw [hc.2.1, hc.2.2.1]
        rwa [show o - c - (o - a) = a - c by omega]
    have hchain' : (a :: c :: rest).IsChain (· > ·) := by
      rw [List.isChain_iff_pairwise] at hchain ⊢
      exact hchain.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
    have hle_o' : ∀ x ∈ a :: c :: rest, x ≤ o := fun x hx ↦
      hle_o x (by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    exact ih hchain' hle_o' hc'
  | case2 a b c rest _ ih =>
    have hs_tail : Covers ⟨o, b :: c :: rest, l, h⟩
        ⟨o, sparsifyFull (gap l h) (b :: c :: rest), l, h⟩ :=
      ih hchain.tail (fun x hx ↦ hle_o x (List.mem_cons_of_mem _ hx)) (Covers.refl _)
    have hsub_sp := sparsifyFull_sublist (gap l h) (b :: c :: rest)
    have hcons : Covers ⟨o, a :: b :: c :: rest, l, h⟩
        ⟨o, a :: sparsifyFull (gap l h) (b :: c :: rest), l, h⟩ := by
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · rintro y ⟨z, hz, hzo, rfl⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨z, List.mem_cons_self, hzo, rfl⟩
        · exact ⟨z, List.mem_cons_of_mem _ (hsub_sp.subset hz), hzo, rfl⟩
      · rintro v ⟨z, hz, hzo, rfl⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl ⟨z, List.mem_cons_self, hzo, rfl⟩
        · have lift : ∀ w ∈ (⟨o, sparsifyFull (gap l h) (b :: c :: rest), l, h⟩ :
              CountingSet).repSet,
              w ∈ (⟨o, a :: sparsifyFull (gap l h) (b :: c :: rest), l, h⟩ :
              CountingSet).repSet := fun w ⟨z', hz', hzo', hEq⟩ ↦
            ⟨z', List.mem_cons_of_mem _ hz', hzo', hEq⟩
          rcases hs_tail.2.2.2.2 (o - z) ⟨z, hz, hzo, rfl⟩ with h1 | ⟨u, hu, hlu, huv⟩ |
              ⟨u, hu, u', hu', huv, hvu', huu'⟩
          · exact Or.inl (lift _ h1)
          · exact Or.inr (Or.inl ⟨u, lift _ hu, hlu, huv⟩)
          · exact Or.inr (Or.inr ⟨u, lift _ hu, u', lift _ hu', huv, hvu', huu'⟩)
    exact hc.trans hcons
  | case3 _ _ => exact hc

theorem Covers.merge_sparseMerge {s₁ s₂ s₁' s₂' : CountingSet}
    (hwf₁' : s₁'.WellFormed) (hwf₂' : s₂'.WellFormed)
    (hsp₁' : s₁'.IsSparse) (hsp₂' : s₂'.IsSparse)
    (hl : s₁.low = s₂.low) (hh : s₁.high = s₂.high)
    (hc₁ : Covers s₁ s₁') (hc₂ : Covers s₂ s₂') :
    Covers (merge s₁ s₂) (sparseMerge s₁' s₂') := by
  have hl' : s₁'.low = s₂'.low := hc₁.2.1.symm.trans (hl.trans hc₂.2.1)
  have hh' : s₁'.high = s₂'.high := hc₁.2.2.1.symm.trans (hh.trans hc₂.2.2.1)
  have hcm : Covers (merge s₁ s₂) (merge s₁' s₂') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [merge_offset, hc₁.1, hc₂.1]
    · simp only [merge_low hl, merge_low hl', hc₁.2.1]
    · simp only [merge_high hh, merge_high hh', hc₁.2.2.1]
    · simp only [merge_repSet]
      exact Set.union_subset_union hc₁.2.2.2.1 hc₂.2.2.2.1
    · intro v hv
      simp only [merge_repSet, Set.mem_union] at hv ⊢
      rw [merge_low hl, merge_high hh]
      rcases hv with hv₁ | hv₂
      · rcases hc₁.2.2.2.2 v hv₁ with h | ⟨a, ha, hla, hav⟩ | ⟨a, ha, b, hb, hav, hvb, hba⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl ⟨a, Or.inl ha, hla, hav⟩)
        · exact Or.inr (Or.inr ⟨a, Or.inl ha, b, Or.inl hb, hav, hvb, hba⟩)
      · rcases hc₂.2.2.2.2 v hv₂ with h | ⟨a, ha, hla, hav⟩ | ⟨a, ha, b, hb, hav, hvb, hba⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl ⟨a, Or.inr ha, hl ▸ hla, hav⟩)
        · exact Or.inr (Or.inr ⟨a, Or.inr ha, b, Or.inr hb, hav, hvb, hl ▸ hh ▸ hba⟩)
  have hmwf' := mergeM_wellFormed hwf₁' hwf₂' hh'
  have hsp_eq : sparseMerge s₁' s₂' =
      ⟨(merge s₁' s₂').offset,
       sparsifyFull (gap (merge s₁' s₂').low (merge s₁' s₂').high) (merge s₁' s₂').list,
       (merge s₁' s₂').low, (merge s₁' s₂').high⟩ := by
    by_cases ho : s₂'.offset ≤ s₁'.offset
    · rw [sparseMerge_of_le ho, merge_of_le ho, sparseMergeOrderedM_eq_full hwf₁' hwf₂' hsp₁',
        mergeOrderedM_ret_offset, mergeOrderedM_ret_low, mergeOrderedM_ret_high]
    · rw [sparseMerge_of_gt ho, merge_of_gt ho, sparseMergeOrderedM_eq_full hwf₂' hwf₁' hsp₂',
        mergeOrderedM_ret_offset, mergeOrderedM_ret_low, mergeOrderedM_ret_high]
  rw [hsp_eq]
  exact covers_sparsifyFull hmwf'.2.1 (fun x hx ↦ (hmwf'.2.2 x hx).1) hcm

/-- From `Covers s s'`, every value `n ∈ (N_s \ N_{s'}) ∩ [l, h]` has a witness
`n' ∈ N_{s'} ∩ [l, h]`, and hence `check(s) = check(s')` (`main.tex:1118-1125`). -/
theorem Covers.witness_in_interval {s s' : CountingSet} (hwf : s.WellFormed)
    (hc : Covers s s') {n : ℕ} (hn : n ∈ s.repSet) (hlo : s.low ≤ n) (hhi : (n : ℕ∞) ≤ s.high) :
    ∃ n' ∈ s'.repSet, s.low ≤ n' ∧ (n' : ℕ∞) ≤ s.high := by
  rcases hc.2.2.2.2 n hn with hn' | ⟨a, ha, hla, han⟩ | ⟨a, _, b, hb, hnb, _, _⟩
  · exact ⟨n, hn', hlo, hhi⟩
  · exact ⟨a, ha, hla, le_trans (by exact_mod_cast (le_of_lt han)) hhi⟩
  · have hb_s : b ∈ s.repSet := hc.2.2.2.1 hb
    obtain ⟨x, hx, _, rfl⟩ := hb_s
    exact ⟨s.offset - x, hb, by omega, (hwf.2.2 x hx).2⟩

theorem Covers.check_eq {s s' : CountingSet} (hwf : s.WellFormed) (hwf' : s'.WellFormed)
    (hc : Covers s s') : s.check = s'.check := by
  apply Bool.eq_iff_iff.mpr
  rw [check_eq_true_iff hwf, check_eq_true_iff hwf', ← hc.2.1, ← hc.2.2.1]
  constructor
  · rintro ⟨n, hn, hlo, hhi⟩
    exact hc.witness_in_interval hwf hn hlo hhi
  · rintro ⟨n, hn, hlo, hhi⟩
    exact ⟨n, hc.2.2.2.1 hn, hlo, hhi⟩

theorem Covers.nonempty_iff {s s' : CountingSet} (hwf : s.WellFormed) (hwf' : s'.WellFormed)
    (hc : Covers s s') : s.list ≠ [] ↔ s'.list ≠ [] := by
  constructor
  · intro hne hemp
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s.list hne
    have hv : s.offset - x ∈ s.repSet := ⟨x, hx, (hwf.2.2 x hx).1, rfl⟩
    rcases hc.2.2.2.2 _ hv with h | ⟨a, ha, _⟩ | ⟨a, ha, _⟩
    · obtain ⟨y, hy, _⟩ := h; simp [hemp] at hy
    · obtain ⟨y, hy, _⟩ := ha; simp [hemp] at hy
    · obtain ⟨y, hy, _⟩ := ha; simp [hemp] at hy
  · intro hne hemp
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s'.list hne
    have hv : s'.offset - x ∈ s'.repSet := ⟨x, hx, (hwf'.2.2 x hx).1, rfl⟩
    obtain ⟨y, hy, _⟩ := hc.2.2.2.1 hv
    simp [hemp] at hy

/-- Parallel execution of corresponding standard and sparse counting-set operations from
`init l h` (`main.tex:1118-1125`). -/
inductive ParallelCountingPair (l : ℕ) (h : ℕ∞) : CountingSet → CountingSet → Prop where
  | init : ParallelCountingPair l h (init l h) (init l h)
  | inc {s s'} : ParallelCountingPair l h s s' → ParallelCountingPair l h s.inc s'.inc
  | addOne {s s'} : ParallelCountingPair l h s s' → s.PosValues → s'.PosValues →
      ParallelCountingPair l h s.addOne s'.sparseAddOne
  | merge {s₁ s₁' s₂ s₂'} : ParallelCountingPair l h s₁ s₁' → ParallelCountingPair l h s₂ s₂' →
      ParallelCountingPair l h (merge s₁ s₂) (sparseMerge s₁' s₂')

/-- **Lemma 3** (`lemma:sparse-counting-set`, `main.tex:1118-1140`): for any standard
counting-set `s` and corresponding sparse counting-set `s'` produced by the corresponding
sequence of sparse operations, `N_{s'} ⊆ N_s`, every `n ∈ (N_s \ N_{s'}) ∩ [l, h]` has a witness
`n' ∈ N_{s'} ∩ [l, h]`, and `check(s) = check(s')`. -/
theorem lemma_sparse_counting_set {l : ℕ} {h : ℕ∞} (hlh : (l : ℕ∞) ≤ h) (h1 : (1 : ℕ∞) ≤ h)
    {s s' : CountingSet} (hp : ParallelCountingPair l h s s') :
    s'.repSet ⊆ s.repSet ∧
    (∀ n ∈ s.repSet \ s'.repSet, l ≤ n → (n : ℕ∞) ≤ h →
      ∃ n' ∈ s'.repSet, l ≤ n' ∧ (n' : ℕ∞) ≤ h) ∧
    s.check = s'.check := by
  have hmain : s.WellFormed ∧ s'.WellFormed ∧ s'.IsSparse ∧ s.low = l ∧ s.high = h ∧
      Covers s s' := by
    induction hp with
    | init =>
      exact ⟨init_wellFormed hlh, init_wellFormed hlh, init_isSparse l h, rfl, rfl,
        Covers.refl _⟩
    | inc _ ih =>
      exact ⟨inc_wellFormed ih.1, inc_wellFormed ih.2.1, inc_isSparse ih.2.2.1,
        ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.inc ih.1 ih.2.1⟩
    | addOne _ hp₁ hp₂ ih =>
      have h1' : (1 : ℕ∞) ≤ _ := (ih.2.2.2.2.2.2.2.1 ▸ ih.2.2.2.2.1) ▸ h1
      exact ⟨addOne_wellFormed ih.1 hp₁ (ih.2.2.2.2.1 ▸ h1),
        sparseAddOne_wellFormed ih.2.1 hp₂ h1',
        sparseAddOne_isSparse hp₂ ih.2.2.1,
        ih.2.2.2.1, ih.2.2.2.2.1,
        ih.2.2.2.2.2.addOne_sparseAddOne ih.2.1 hp₁ hp₂ h1'⟩
    | merge _ _ ih₁ ih₂ =>
      have hl12 : _ = _ := ih₁.2.2.2.1.trans ih₂.2.2.2.1.symm
      have hh12 : _ = _ := ih₁.2.2.2.2.1.trans ih₂.2.2.2.2.1.symm
      have hh12' : _ = _ := ih₁.2.2.2.2.2.2.2.1.symm.trans (hh12.trans ih₂.2.2.2.2.2.2.2.1)
      exact ⟨mergeM_wellFormed ih₁.1 ih₂.1 hh12,
        sparseMergeM_wellFormed ih₁.2.1 ih₂.2.1 ih₁.2.2.1 ih₂.2.2.1 hh12',
        sparseMergeM_isSparse ih₁.2.1 ih₂.2.1 ih₁.2.2.1 ih₂.2.2.1 hh12',
        (mergeM_low hl12).trans ih₁.2.2.2.1,
        (mergeM_high hh12).trans ih₁.2.2.2.2.1,
        Covers.merge_sparseMerge ih₁.2.1 ih₂.2.1 ih₁.2.2.1 ih₂.2.2.1 hl12 hh12
          ih₁.2.2.2.2.2 ih₂.2.2.2.2.2⟩
  refine ⟨hmain.2.2.2.2.2.2.2.2.1, ?_, hmain.2.2.2.2.2.check_eq hmain.1 hmain.2.1⟩
  intro n hn hlo hhi
  have := hmain.2.2.2.2.2.witness_in_interval hmain.1 hn.1 (hmain.2.2.2.1 ▸ hlo)
    (hmain.2.2.2.2.1 ▸ hhi)
  simpa [hmain.2.2.2.1, hmain.2.2.2.2.1] using this

end CountingSet

end Papers.arxiv_2606_26679
