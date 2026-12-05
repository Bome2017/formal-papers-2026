/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.BlockMarkovChain

/-!
# Block Markov Chain Combinatorics and Surprise Representation (Step 3)

This module formalizes the combinatorial trajectory factorization and Step 3 (`eq:equivalence` and
`eq:MC_surprise_representation`) of the minimax lower bound proof in Nakul, Muthukumar, and
Pananjady (`arXiv:2609.19529v1`, Section 4.1):

- `IsValidCounterPath`, `counterPathWeight`, `blockIndex`, `numBlocks`, `counterHitSet`, and
  `counterCount`: valid counter sequences on `Fin (m + 1)` and their block structure.
- `validTrajEquiv`: exact bijection between block-labeled counter paths `(L, Y)` and valid
  length-`(m + 1)` Markov trajectories.
- `prefixLaw_blockMarkovLaw_decodeValidTraj`, `prefixLaw_blockMarkovLaw_eq_zero_of_not_valid`, and
  `sum_counterPathWeight_eq_one`: exact prefix-law factorization.
- `mc_surprise_representation` (`eq:MC_surprise_representation`): exact conditional i.i.d.
  formula `surpriseProb (blockMarkovLaw ...) ... n = ∑ L, counterPathWeight * iidSurpriseProb`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2609_19529

section CounterCombinatorics

/-- A counter sequence `L : Fin (m + 1) → Fin ℓ` is valid if whenever `L i > 0` (`(L i).1 ≠ 0`),
the next counter satisfies `(L (i + 1)).1 + 1 = (L i).1`. -/
def IsValidCounterPath (ℓ m : ℕ) (L : Fin (m + 1) → Fin ℓ) : Prop :=
  ∀ i : Fin m, (L i.castSucc).1 ≠ 0 → (L i.succ).1 + 1 = (L i.castSucc).1

lemma isValidCounterPath_iff (ℓ m : ℕ) (L : Fin (m + 1) → Fin ℓ) :
    IsValidCounterPath ℓ m L ↔
      ∀ i : Fin m, (L i.castSucc).1 ≠ 0 → (L i.succ).1 + 1 = (L i.castSucc).1 := Iff.rfl

instance instDecidable_isValidCounterPath (ℓ m : ℕ) (L : Fin (m + 1) → Fin ℓ) :
    Decidable (IsValidCounterPath ℓ m L) :=
  decidable_of_iff (∀ i : Fin m, (L i.castSucc).1 ≠ 0 → (L i.succ).1 + 1 = (L i.castSucc).1)
    (isValidCounterPath_iff ℓ m L).symm

/-- Marginal probability mass of a counter path `L : Fin (m + 1) → Fin ℓ` under the stationary
block-counter Markov chain. -/
def counterPathWeight (ℓ m : ℕ) (L : Fin (m + 1) → Fin ℓ) : ℝ :=
  if IsValidCounterPath ℓ m L then
    blockCounterStationary ℓ (L 0) *
      ∏ i : Fin m, (if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1)
  else 0

lemma counterPathWeight_def (ℓ m : ℕ) (L : Fin (m + 1) → Fin ℓ) :
    counterPathWeight ℓ m L =
      if IsValidCounterPath ℓ m L then
        blockCounterStationary ℓ (L 0) *
          ∏ i : Fin m, (if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1)
      else 0 := by rfl

lemma counterPathWeight_nonneg {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) :
    0 ≤ counterPathWeight ℓ m L := by
  rw [counterPathWeight_def]
  split_ifs
  · exact mul_nonneg (blockCounterStationary_nonneg ℓ (L 0))
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity)
  · exact le_rfl

lemma counterPathWeight_pos {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) {L : Fin (m + 1) → Fin ℓ}
    (hL : IsValidCounterPath ℓ m L) : 0 < counterPathWeight ℓ m L := by
  rw [counterPathWeight_def, ite_eq_left hL, blockCounterStationary_def]
  refine mul_pos ?_ (Finset.prod_pos fun i _ ↦ by split_ifs <;> positivity)
  have h1 : 0 < ((ℓ - (L 0).1 : ℕ) : ℝ) := by
    have := (L 0).isLt
    exact_mod_cast (by omega : 0 < ℓ - (L 0).1)
  have hden : (0 : ℝ) < ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hℓ (by omega)
  positivity

/-- Zero-indexed block index `B_t - 1` containing step `t : Fin (m + 1)`: number of resets
`L_s = 0` strictly before `t`. -/
def blockIndex {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (t : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun s : Fin m ↦ s.1 < t.1 ∧ (L s.castSucc).1 = 0).card

lemma blockIndex_def {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (t : Fin (m + 1)) :
    blockIndex L t =
      (Finset.univ.filter fun s : Fin m ↦ s.1 < t.1 ∧ (L s.castSucc).1 = 0).card := by rfl

/-- Total number of blocks `n_iid` intersecting a trajectory of length `m + 1`. -/
def numBlocks {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) : ℕ :=
  1 + (Finset.univ.filter fun s : Fin m ↦ (L s.castSucc).1 = 0).card

lemma numBlocks_def {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) :
    numBlocks L = 1 + (Finset.univ.filter fun s : Fin m ↦ (L s.castSucc).1 = 0).card := by rfl

lemma one_le_numBlocks {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) : 1 ≤ numBlocks L :=
  Nat.le_add_right 1 _

lemma blockIndex_zero {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) : blockIndex L 0 = 0 := by
  simp [blockIndex]

lemma blockIndex_succ {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (i : Fin m) :
    blockIndex L i.succ = blockIndex L i.castSucc + if (L i.castSucc).1 = 0 then 1 else 0 := by
  rw [blockIndex_def, blockIndex_def]
  have hi_not : i ∉ Finset.univ.filter
      (fun s : Fin m ↦ s.1 < i.castSucc.1 ∧ (L s.castSucc).1 = 0) := by simp
  by_cases h0 : (L i.castSucc).1 = 0
  · rw [ite_eq_left h0]
    have heq : (Finset.univ.filter fun s : Fin m ↦ s.1 < i.succ.1 ∧ (L s.castSucc).1 = 0) =
        insert i (Finset.univ.filter fun s : Fin m ↦
          s.1 < i.castSucc.1 ∧ (L s.castSucc).1 = 0) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro ⟨hs, hs0⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq'
        · exact Or.inr ⟨hlt, hs0⟩
        · exact Or.inl (Fin.ext heq')
      · rintro (rfl | ⟨hlt, hs0⟩)
        · exact ⟨Nat.lt_succ_self s.1, h0⟩
        · exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self i.1), hs0⟩
    rw [heq, Finset.card_insert_of_notMem hi_not]
  · rw [ite_eq_right h0]
    have heq : (Finset.univ.filter fun s : Fin m ↦ s.1 < i.succ.1 ∧ (L s.castSucc).1 = 0) =
        Finset.univ.filter fun s : Fin m ↦ s.1 < i.castSucc.1 ∧ (L s.castSucc).1 = 0 := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro ⟨hs, hs0⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq'
        · exact ⟨hlt, hs0⟩
        · have hs_eq : s = i := Fin.ext heq'
          exact absurd (hs_eq ▸ hs0) h0
      · intro ⟨hlt, hs0⟩
        exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self i.1), hs0⟩
    rw [heq, add_zero]

lemma blockIndex_mono {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) {s t : Fin (m + 1)} (hst : s ≤ t) :
    blockIndex L s ≤ blockIndex L t := by
  rw [blockIndex_def, blockIndex_def]
  exact Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 hst, hx.2⟩

lemma blockIndex_lt_numBlocks {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (t : Fin (m + 1)) :
    blockIndex L t < numBlocks L := by
  have hsub : (Finset.univ.filter fun s : Fin m ↦ s.1 < t.1 ∧ (L s.castSucc).1 = 0) ⊆
      Finset.univ.filter fun s : Fin m ↦ (L s.castSucc).1 = 0 := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.2
  have hle := Finset.card_le_card hsub
  rw [blockIndex_def, numBlocks_def]
  omega

/-- Block index of step `t` bundled as `Fin (numBlocks L)`. -/
def blockIndexFin {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (t : Fin (m + 1)) : Fin (numBlocks L) :=
  ⟨blockIndex L t, blockIndex_lt_numBlocks L t⟩

lemma blockIndex_last {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) :
    blockIndex L (Fin.last m) = numBlocks L - 1 := by
  have heq : (Finset.univ.filter fun s : Fin m ↦ s.1 < (Fin.last m).1 ∧ (L s.castSucc).1 = 0) =
      Finset.univ.filter fun s : Fin m ↦ (L s.castSucc).1 = 0 := by
    ext s
    simp [Fin.val_last]
  rw [blockIndex_def, numBlocks_def, heq]
  omega

lemma exists_blockIndex_eq {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (b : Fin (numBlocks L)) :
    ∃ t : Fin (m + 1), blockIndex L t = b.1 := by
  have haux : ∀ j : ℕ, (hj : j ≤ m) → b.1 ≤ blockIndex L ⟨j, by omega⟩ →
      ∃ t : Fin (m + 1), blockIndex L t = b.1 := by
    intro j hj hle
    induction j with
    | zero =>
      have hb0 : b.1 = 0 := by
        have := blockIndex_zero L
        have h0' : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0', this] at hle
        omega
      exact ⟨0, by rw [blockIndex_zero, hb0]⟩
    | succ j ih =>
      by_cases heq : blockIndex L ⟨j + 1, by omega⟩ = b.1
      · exact ⟨⟨j + 1, by omega⟩, heq⟩
      · have hj_lt : j < m := by omega
        let i : Fin m := ⟨j, hj_lt⟩
        have hstep := blockIndex_succ L i
        have hi_cast : i.castSucc = ⟨j, by omega⟩ := rfl
        have hi_succ : i.succ = ⟨j + 1, by omega⟩ := rfl
        rw [hi_cast, hi_succ] at hstep
        refine ih (by omega) ?_
        split_ifs at hstep <;> omega
  have hb_le : b.1 ≤ blockIndex L (Fin.last m) := by
    rw [blockIndex_last]
    have := b.isLt
    omega
  exact haux m le_rfl (by simpa [Fin.last] using hb_le)

/-- Earliest step `t : Fin (m + 1)` belonging to block `b : Fin (numBlocks L)`. -/
private def blockRep {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (b : Fin (numBlocks L)) :
    Fin (m + 1) :=
  (Finset.univ.filter fun t : Fin (m + 1) ↦ blockIndex L t = b.1).min' (by
    obtain ⟨t, ht⟩ := exists_blockIndex_eq L b
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩)

private lemma blockIndex_blockRep {ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ) (b : Fin (numBlocks L)) :
    blockIndex L (blockRep L b) = b.1 := by
  rw [blockRep]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun t : Fin (m + 1) ↦ blockIndex L t = b.1) _)).2

private lemma ne_zero_of_lt_of_blockIndex_eq {ℓ m : ℕ} {L : Fin (m + 1) → Fin ℓ}
    {s t : Fin (m + 1)} (hst : s.1 ≤ t.1) (heq : blockIndex L s = blockIndex L t)
    {i : Fin m} (his : s.1 ≤ i.1) (hit : i.1 < t.1) : (L i.castSucc).1 ≠ 0 := by
  intro hi0
  have hi_mem : i ∈ Finset.univ.filter fun u : Fin m ↦ u.1 < t.1 ∧ (L u.castSucc).1 = 0 := by
    simp [hit, hi0]
  have hi_not : i ∉ Finset.univ.filter fun u : Fin m ↦ u.1 < s.1 ∧ (L u.castSucc).1 = 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro hlt; exact absurd hlt (not_lt.mpr his)
  have hsub : Finset.univ.filter (fun u : Fin m ↦ u.1 < s.1 ∧ (L u.castSucc).1 = 0) ⊂
      Finset.univ.filter (fun u : Fin m ↦ u.1 < t.1 ∧ (L u.castSucc).1 = 0) :=
    Finset.ssubset_iff_of_subset (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨lt_of_lt_of_le hu.1 hst, hu.2⟩) |>.mpr ⟨i, hi_mem, hi_not⟩
  have hlt_card := Finset.card_lt_card hsub
  rw [blockIndex_def, blockIndex_def] at heq
  omega

/-- Along a valid counter path, distinct indices `s ≠ t` with the same counter value `L s = L t`
must lie in distinct blocks (`blockIndex L s ≠ blockIndex L t`). -/
lemma blockIndex_ne_of_counter_eq {ℓ m : ℕ} {L : Fin (m + 1) → Fin ℓ}
    (hL : IsValidCounterPath ℓ m L) {s t : Fin (m + 1)} (hst : s ≠ t) (hcnt : L s = L t) :
    blockIndex L s ≠ blockIndex L t := by
  intro heq
  have hdesc : ∀ a b : ℕ, (ha : a ≤ m) → (hb : b ≤ m) → a ≤ b →
      blockIndex L ⟨a, by omega⟩ = blockIndex L ⟨b, by omega⟩ →
      (L ⟨b, by omega⟩).1 + (b - a) = (L ⟨a, by omega⟩).1 := by
    intro a b ha hb hab heq_ab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hbm : b ≤ m := by omega
        let i : Fin m := ⟨b, by omega⟩
        have hstep_ne : (L i.castSucc).1 ≠ 0 :=
          ne_zero_of_lt_of_blockIndex_eq (s := ⟨a, by omega⟩) (t := ⟨b + 1, by omega⟩)
            hab heq_ab (by change a ≤ b; omega) (by change b < b + 1; omega)
        have hdrop := hL i hstep_ne
        have heq_b : blockIndex L ⟨a, by omega⟩ = blockIndex L ⟨b, by omega⟩ := by
          have h1 := blockIndex_mono L (show (⟨a, by omega⟩ : Fin (m + 1)) ≤ ⟨b, by omega⟩ from
            by change a ≤ b; omega)
          have h2 := blockIndex_mono L (show (⟨b, by omega⟩ : Fin (m + 1)) ≤ ⟨b + 1, by omega⟩ from
            by change b ≤ b + 1; omega)
          omega
        have ihb := ih hbm (by omega) heq_b
        have hc1 : i.castSucc = ⟨b, by omega⟩ := rfl
        have hc2 : i.succ = ⟨b + 1, by omega⟩ := rfl
        rw [hc1, hc2] at hdrop
        omega
  have hs_le : s.1 ≤ m := by omega
  have ht_le : t.1 ≤ m := by omega
  have hs_fin : (⟨s.1, by omega⟩ : Fin (m + 1)) = s := Fin.ext rfl
  have ht_fin : (⟨t.1, by omega⟩ : Fin (m + 1)) = t := Fin.ext rfl
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with hlt | hgt
  · have hd := hdesc s.1 t.1 hs_le ht_le hlt.le (by simpa [hs_fin, ht_fin] using heq)
    rw [hs_fin, ht_fin] at hd
    have hval : (L s).1 = (L t).1 := congrArg Fin.val hcnt
    omega
  · have hd := hdesc t.1 s.1 ht_le hs_le hgt.le (by simpa [hs_fin, ht_fin] using heq.symm)
    rw [hs_fin, ht_fin] at hd
    have hval : (L s).1 = (L t).1 := congrArg Fin.val hcnt
    omega

/-- A trajectory `w : Fin (m + 1) → Fin (k + 1) × Fin ℓ` has block-constant labels if whenever
`(w i).2 > 0`, the label does not change at step `i + 1`. -/
def IsBlockConstLabels (ℓ m k : ℕ) (w : Fin (m + 1) → Fin (k + 1) × Fin ℓ) : Prop :=
  ∀ i : Fin m, (w i.castSucc).2.1 ≠ 0 → (w i.succ).1 = (w i.castSucc).1

lemma isBlockConstLabels_iff (ℓ m k : ℕ) (w : Fin (m + 1) → Fin (k + 1) × Fin ℓ) :
    IsBlockConstLabels ℓ m k w ↔
      ∀ i : Fin m, (w i.castSucc).2.1 ≠ 0 → (w i.succ).1 = (w i.castSucc).1 := Iff.rfl

instance instDecidable_isBlockConstLabels (ℓ m k : ℕ) (w : Fin (m + 1) → Fin (k + 1) × Fin ℓ) :
    Decidable (IsBlockConstLabels ℓ m k w) :=
  decidable_of_iff (∀ i : Fin m, (w i.castSucc).2.1 ≠ 0 → (w i.succ).1 = (w i.castSucc).1)
    (isBlockConstLabels_iff ℓ m k w).symm

lemma label_eq_of_blockIndex_eq {ℓ m k : ℕ} {w : Fin (m + 1) → Fin (k + 1) × Fin ℓ}
    (hw : IsBlockConstLabels ℓ m k w) {s t : Fin (m + 1)}
    (heq : blockIndex (fun u ↦ (w u).2) s = blockIndex (fun u ↦ (w u).2) t) :
    (w s).1 = (w t).1 := by
  have hconst : ∀ a b : ℕ, (ha : a ≤ m) → (hb : b ≤ m) → a ≤ b →
      blockIndex (fun u ↦ (w u).2) ⟨a, by omega⟩ =
        blockIndex (fun u ↦ (w u).2) ⟨b, by omega⟩ →
      (w ⟨b, by omega⟩).1 = (w ⟨a, by omega⟩).1 := by
    intro a b ha hb hab heq_ab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hbm : b ≤ m := by omega
        let i : Fin m := ⟨b, by omega⟩
        have hstep_ne : (w i.castSucc).2.1 ≠ 0 :=
          ne_zero_of_lt_of_blockIndex_eq (L := fun u ↦ (w u).2)
            (s := ⟨a, by omega⟩) (t := ⟨b + 1, by omega⟩)
            hab heq_ab (by change a ≤ b; omega) (by change b < b + 1; omega)
        have hstep_eq := hw i hstep_ne
        have heq_b : blockIndex (fun u ↦ (w u).2) ⟨a, by omega⟩ =
            blockIndex (fun u ↦ (w u).2) ⟨b, by omega⟩ := by
          have h1 := blockIndex_mono (fun u ↦ (w u).2)
            (show (⟨a, by omega⟩ : Fin (m + 1)) ≤ ⟨b, by omega⟩ from by change a ≤ b; omega)
          have h2 := blockIndex_mono (fun u ↦ (w u).2)
            (show (⟨b, by omega⟩ : Fin (m + 1)) ≤ ⟨b + 1, by omega⟩ from by change b ≤ b + 1; omega)
          omega
        have hc1 : i.castSucc = ⟨b, by omega⟩ := rfl
        have hc2 : i.succ = ⟨b + 1, by omega⟩ := rfl
        rw [hc1, hc2] at hstep_eq
        exact hstep_eq.trans (ih hbm (by omega) heq_b)
  have hs_fin : (⟨s.1, by omega⟩ : Fin (m + 1)) = s := Fin.ext rfl
  have ht_fin : (⟨t.1, by omega⟩ : Fin (m + 1)) = t := Fin.ext rfl
  rcases le_total s.1 t.1 with hst | hts
  · have h := hconst s.1 t.1 (by omega) (by omega) hst (by simpa [hs_fin, ht_fin] using heq)
    simpa [hs_fin, ht_fin] using h.symm
  · have h := hconst t.1 s.1 (by omega) (by omega) hts (by simpa [hs_fin, ht_fin] using heq.symm)
    simpa [hs_fin, ht_fin] using h

/-- Sigma-type of valid counter paths paired with one label per block. -/
abbrev ValidTrajType (k ℓ m : ℕ) : Type :=
  Σ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L}, (Fin (numBlocks L.1) → Fin (k + 1))

/-- Subtype of length-`m + 1` Markov-chain trajectories satisfying valid counter descent and
block-constant labels. -/
abbrev ValidPrefixSet (k ℓ m : ℕ) : Type :=
  {w : Fin (m + 1) → Fin (k + 1) × Fin ℓ //
    IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w}

/-- Decode `(L, Y) : ValidTrajType k ℓ m` to its trajectory `t ↦ (Y (blockIndexFin L t), L t)`. -/
abbrev decodeValidTraj {k ℓ m : ℕ} (z : ValidTrajType k ℓ m) :
    Fin (m + 1) → Fin (k + 1) × Fin ℓ :=
  fun t ↦ (z.2 (blockIndexFin z.1.1 t), z.1.1 t)

/-- Equivalence between block-indexed `(L, Y)` representations and valid Markov trajectories. -/
def validTrajEquiv (k ℓ m : ℕ) : ValidTrajType k ℓ m ≃ ValidPrefixSet k ℓ m where
  toFun z := ⟨decodeValidTraj z, z.1.2, fun i hi ↦ by
    dsimp only [decodeValidTraj, blockIndexFin]
    have h0 : (z.1.1 i.castSucc).1 ≠ 0 := hi
    have hb : blockIndex z.1.1 i.succ = blockIndex z.1.1 i.castSucc := by
      rw [blockIndex_succ, ite_eq_right h0, add_zero]
    exact congrArg z.2 (Fin.ext hb)⟩
  invFun w :=
    ⟨⟨fun t ↦ (w.1 t).2, w.2.1⟩,
     fun b ↦ (w.1 (blockRep (fun t ↦ (w.1 t).2) b)).1⟩
  left_inv z := by
    rcases z with ⟨⟨L, hL⟩, Y⟩
    refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (funext fun b ↦ ?_))
    dsimp only [decodeValidTraj, blockIndexFin]
    congr 1
    exact Fin.ext (blockIndex_blockRep L b)
  right_inv w := by
    rcases w with ⟨w, hwL, hwc⟩
    refine Subtype.ext (funext fun t ↦ Prod.ext ?_ rfl)
    dsimp only [decodeValidTraj, blockIndexFin]
    let L' : Fin (m + 1) → Fin ℓ := fun u ↦ (w u).2
    have hbi : blockIndex L' (blockRep L' ⟨blockIndex L' t, blockIndex_lt_numBlocks L' t⟩) =
        blockIndex L' t := blockIndex_blockRep L' ⟨blockIndex L' t, blockIndex_lt_numBlocks L' t⟩
    exact label_eq_of_blockIndex_eq hwc hbi

lemma validTrajEquiv_coe_apply (k ℓ m : ℕ) (z : ValidTrajType k ℓ m) :
    (validTrajEquiv k ℓ m z).1 = decodeValidTraj z := by rfl

lemma validTrajEquiv_symm_fst (k ℓ m : ℕ) (w : ValidPrefixSet k ℓ m) :
    ((validTrajEquiv k ℓ m).symm w).1.1 = fun t ↦ (w.1 t).2 := by rfl

lemma decodeValidTraj_validTrajEquiv_symm (k ℓ m : ℕ) (w : ValidPrefixSet k ℓ m) :
    decodeValidTraj ((validTrajEquiv k ℓ m).symm w) = w.1 :=
  (validTrajEquiv_coe_apply k ℓ m _).symm.trans
    (congrArg Subtype.val ((validTrajEquiv k ℓ m).apply_symm_apply w))

lemma prod_spikeUniformDist_blocks {k ℓ m : ℕ} (L : Fin (m + 1) → Fin ℓ)
    (Y : Fin (numBlocks L) → Fin (k + 1)) (q : ℝ) :
    spikeUniformDist k q (Y (blockIndexFin L 0)) *
        ∏ i : Fin m, (if (L i.castSucc).1 = 0 then
          spikeUniformDist k q (Y (blockIndexFin L i.succ)) else 1) =
      ∏ b : Fin (numBlocks L), spikeUniformDist k q (Y b) := by
  let R : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (L i.castSucc).1 = 0
  let g : Fin m → Fin (numBlocks L) := fun i ↦ blockIndexFin L i.succ
  have hprod_R : (∏ i : Fin m, (if (L i.castSucc).1 = 0 then
      spikeUniformDist k q (Y (blockIndexFin L i.succ)) else 1)) =
      ∏ i ∈ R, (fun b ↦ spikeUniformDist k q (Y b)) (g i) := by
    rw [← Finset.prod_filter (p := fun i : Fin m ↦ (L i.castSucc).1 = 0)]
  have hinj : Set.InjOn g R := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have heq_val : blockIndex L i₁.succ = blockIndex L i₂.succ := congrArg Fin.val heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : i₁.succ ≤ i₂.castSucc := by change i₁.1 + 1 ≤ i₂.1; omega
      have hm := blockIndex_mono L hle
      have hs2 := blockIndex_succ L i₂
      rw [ite_eq_left hi₂] at hs2
      omega
    · have hle : i₂.succ ≤ i₁.castSucc := by change i₂.1 + 1 ≤ i₁.1; omega
      have hm := blockIndex_mono L hle
      have hs1 := blockIndex_succ L i₁
      rw [ite_eq_left hi₁] at hs1
      omega
  have b0_lt : 0 < numBlocks L := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_numBlocks L)
  let b0 : Fin (numBlocks L) := ⟨0, b0_lt⟩
  have himg_sub : R.image g ⊆ Finset.univ.erase b0 := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
    have hv := congrArg Fin.val h0
    dsimp only [g, blockIndexFin, b0] at hv
    rw [blockIndex_succ, ite_eq_left hi] at hv
    omega
  have himg_eq : R.image g = Finset.univ.erase b0 := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ b0),
      Finset.card_univ, Fintype.card_fin, numBlocks_def]
    dsimp only [R]
    omega
  have hb0_eq : blockIndexFin L 0 = b0 := Fin.ext (blockIndex_zero L)
  rw [hprod_R, ← Finset.prod_image (f := fun b ↦ spikeUniformDist k q (Y b))
    (fun i₁ hi₁ i₂ hi₂ h ↦ hinj hi₁ hi₂ h), himg_eq, hb0_eq,
    Finset.mul_prod_erase Finset.univ (fun b ↦ spikeUniformDist k q (Y b)) (Finset.mem_univ b0)]

end CounterCombinatorics

section PrefixLawAndSurprise

lemma prefixLaw_blockMarkovLaw_singleton {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Fin (m + 1) → Fin (k + 1) × Fin ℓ) :
    TauCeti.Probability.prefixLaw (blockMarkovLaw k ℓ hk hℓ q hq0 hq1)
        (fun t ω ↦ ω t) (m + 1) {w} =
      ENNReal.ofReal (blockMarkovDist k ℓ q (w 0) *
        ∏ i : Fin m, blockMarkovMatrix k ℓ q (w i.castSucc) (w i.succ)) := by
  rw [blockMarkovLaw_def, Measure.markovChainLaw_prefixLaw_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
  have hprod : ∏ i : Fin m, blockMarkovKernel k ℓ hk hℓ q hq0 hq1 (w i.castSucc) {w i.succ} =
      ENNReal.ofReal (∏ i : Fin m, blockMarkovMatrix k ℓ q (w i.castSucc) (w i.succ)) := by
    simp_rw [blockMarkovKernel_apply_singleton hk hℓ hq0 hq1]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      (isStochasticMatrix_blockMarkovMatrix hk hℓ hq0 hq1).nonneg _ _).symm
  rw [hprod, ← ENNReal.ofReal_mul (by
    rw [blockMarkovDist_def]
    exact mul_nonneg (spikeUniformDist_nonneg hq0 hq1 (w 0).1)
      (blockCounterStationary_nonneg ℓ (w 0).2))]

lemma prefixLaw_blockMarkovLaw_decodeValidTraj {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : ValidTrajType k ℓ m) :
    TauCeti.Probability.prefixLaw (blockMarkovLaw k ℓ hk hℓ q hq0 hq1)
        (fun t ω ↦ ω t) (m + 1) {decodeValidTraj z} =
      ENNReal.ofReal (counterPathWeight ℓ m z.1.1 *
        ∏ b : Fin (numBlocks z.1.1), spikeUniformDist k q (z.2 b)) := by
  rw [prefixLaw_blockMarkovLaw_singleton hk hℓ hq0 hq1]
  congr 1
  rcases z with ⟨⟨L, hL⟩, Y⟩
  have hstep : ∀ i : Fin m,
      blockMarkovMatrix k ℓ q (decodeValidTraj ⟨⟨L, hL⟩, Y⟩ i.castSucc)
        (decodeValidTraj ⟨⟨L, hL⟩, Y⟩ i.succ) =
      (if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) *
        (if (L i.castSucc).1 = 0 then spikeUniformDist k q (Y (blockIndexFin L i.succ))
          else 1) := fun i ↦ by
    dsimp only [decodeValidTraj]
    rw [blockMarkovMatrix_def]
    by_cases h0 : (L i.castSucc).1 = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]; ring
    · have hdrop := hL i h0
      have hb : blockIndex L i.succ = blockIndex L i.castSucc := by
        rw [blockIndex_succ, ite_eq_right h0, add_zero]
      have hy : Y (blockIndexFin L i.succ) = Y (blockIndexFin L i.castSucc) :=
        congrArg Y (Fin.ext hb)
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, ite_eq_left ⟨hy, hdrop⟩]
      ring
  simp_rw [hstep, Finset.prod_mul_distrib]
  rw [blockMarkovDist_def, counterPathWeight_def, ite_eq_left hL]
  calc (spikeUniformDist k q (Y (blockIndexFin L 0)) * blockCounterStationary ℓ (L 0)) *
        ((∏ i : Fin m, if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) *
          ∏ i : Fin m, if (L i.castSucc).1 = 0 then
            spikeUniformDist k q (Y (blockIndexFin L i.succ)) else 1)
      = (blockCounterStationary ℓ (L 0) *
          ∏ i : Fin m, if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) *
        (spikeUniformDist k q (Y (blockIndexFin L 0)) *
          ∏ i : Fin m, if (L i.castSucc).1 = 0 then
            spikeUniformDist k q (Y (blockIndexFin L i.succ)) else 1) := by ring
    _ = _ := by rw [prod_spikeUniformDist_blocks L Y q]

lemma prefixLaw_blockMarkovLaw_eq_zero_of_not_valid {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {w : Fin (m + 1) → Fin (k + 1) × Fin ℓ}
    (hw : ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w)) :
    TauCeti.Probability.prefixLaw (blockMarkovLaw k ℓ hk hℓ q hq0 hq1)
      (fun t ω ↦ ω t) (m + 1) {w} = 0 := by
  rw [prefixLaw_blockMarkovLaw_singleton hk hℓ hq0 hq1]
  have hprod0 : ∏ i : Fin m, blockMarkovMatrix k ℓ q (w i.castSucc) (w i.succ) = 0 := by
    by_contra hne
    refine hw ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi_ne : blockMarkovMatrix k ℓ q (w i.castSucc) (w i.succ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
      rw [blockMarkovMatrix_def, ite_eq_right hi] at hi_ne
      split_ifs at hi_ne with hcond
      · exact hcond.2
      · exact absurd rfl hi_ne
    · have hi_ne : blockMarkovMatrix k ℓ q (w i.castSucc) (w i.succ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
      rw [blockMarkovMatrix_def, ite_eq_right hi] at hi_ne
      split_ifs at hi_ne with hcond
      · exact hcond.1
      · exact absurd rfl hi_ne
  rw [hprod0, mul_zero, ENNReal.ofReal_zero]

lemma sum_prod_spikeUniformDist {k : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hk : 1 ≤ k) (q : ℝ) :
    ∑ Y : ι → Fin (k + 1), ∏ b : ι, spikeUniformDist k q (Y b) = 1 := by
  rw [← Fintype.prod_sum fun (_b : ι) (y : Fin (k + 1)) ↦ spikeUniformDist k q y]
  simp only [spikeUniformDist_sum_eq_one hk q, Finset.prod_const_one]

lemma measureReal_finite_eq_sum_filter {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure β) [IsFiniteMeasure μ] (p : β → Prop)
    [DecidablePred p] :
    μ.real {x | p x} = ∑ x ∈ Finset.univ.filter p, μ.real {x} := by
  have heq : {x : β | p x} = ⋃ x ∈ Finset.univ.filter p, {x} := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ.filter p) (fun x : β ↦ ({x} : Set β)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [heq, measureReal_def, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x})]
  rfl

lemma sum_counterPathWeight_eq_one {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L}, counterPathWeight ℓ m L.1 = 1 := by
  let μ := blockMarkovLaw 1 ℓ le_rfl hℓ (1 / 2) (by norm_num) (by norm_num)
  let P := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1)
  have hprobP : IsProbabilityMeasure P := by
    dsimp only [P]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  have hprob : P.real Set.univ = 1 := probReal_univ
  rw [show (Set.univ : Set (Fin (m + 1) → Fin 2 × Fin ℓ)) = {w | True} from rfl,
    measureReal_finite_eq_sum_filter] at hprob
  simp only [Finset.filter_true] at hprob
  have hzero : ∀ w : Fin (m + 1) → Fin 2 × Fin ℓ,
      w ∉ Set.range (Subtype.val ∘ validTrajEquiv 1 ℓ m) → P.real {w} = 0 := by
    intro w hw
    have hnv : ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m 1 w) := by
      intro h
      exact hw ⟨(validTrajEquiv 1 ℓ m).symm ⟨w, h⟩, by simp⟩
    rw [measureReal_def, prefixLaw_blockMarkovLaw_eq_zero_of_not_valid le_rfl hℓ
      (by norm_num) (by norm_num) hnv, ENNReal.toReal_zero]
  have hsum_range : ∑ w : Fin (m + 1) → Fin 2 × Fin ℓ, P.real {w} =
      ∑ z : ValidTrajType 1 ℓ m, P.real {decodeValidTraj z} := by
    have hbij : ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Fin 2 × Fin ℓ ↦
          IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m 1 w), P.real {w} =
        ∑ z : ValidTrajType 1 ℓ m, P.real {decodeValidTraj z} := by
      refine Finset.sum_bij (fun w hw ↦ (validTrajEquiv 1 ℓ m).symm
          ⟨w, (Finset.mem_filter.mp hw).2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        have h := congrArg (fun z ↦ (validTrajEquiv 1 ℓ m z).1) heq
        simpa using h
      · intro z _
        refine ⟨decodeValidTraj z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((validTrajEquiv 1 ℓ m) z).2⟩, ?_⟩
        exact (validTrajEquiv 1 ℓ m).symm_apply_apply z
      · intro w hw
        have hdec : decodeValidTraj ((validTrajEquiv 1 ℓ m).symm
            ⟨w, (Finset.mem_filter.mp hw).2⟩) = w :=
          congrArg Subtype.val ((validTrajEquiv 1 ℓ m).apply_symm_apply _)
        rw [hdec]
    rw [← hbij]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_).symm
    exact hzero w fun ⟨z, hz⟩ ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hz ▸ ((validTrajEquiv 1 ℓ m) z).2⟩)
  rw [hsum_range, Fintype.sum_sigma] at hprob
  have hterm : ∀ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
      ∑ Y : Fin (numBlocks L.1) → Fin 2, P.real {decodeValidTraj ⟨L, Y⟩} =
        counterPathWeight ℓ m L.1 := fun L ↦ by
    have hY : ∀ Y : Fin (numBlocks L.1) → Fin 2,
        P.real {decodeValidTraj ⟨L, Y⟩} =
          counterPathWeight ℓ m L.1 * ∏ b, spikeUniformDist 1 (1 / 2) (Y b) := fun Y ↦ by
      rw [measureReal_def, prefixLaw_blockMarkovLaw_decodeValidTraj le_rfl hℓ
        (by norm_num) (by norm_num) ⟨L, Y⟩, ENNReal.toReal_ofReal]
      exact mul_nonneg (counterPathWeight_nonneg L.1) (Finset.prod_nonneg fun _ _ ↦
        spikeUniformDist_nonneg (by norm_num) (by norm_num) _)
    rw [Finset.sum_congr rfl fun Y _ ↦ hY Y, ← Finset.mul_sum,
      sum_prod_spikeUniformDist (Fin (numBlocks L.1)) le_rfl (1 / 2), mul_one]
  simp_rw [hterm] at hprob
  exact hprob

/-- Indices `i ∈ Fin n` where `L_i = L_n` (`\mathcal{I}_{L_{n+1}}`). -/
def counterHitSet {ℓ n : ℕ} (L : Fin (n + 1) → Fin ℓ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ L i.castSucc = L (Fin.last n)

/-- Number of prior occurrences `N_{L_{n+1}} = |\mathcal{I}_{L_{n+1}}|` of counter `L_n` in
`L_0, ..., L_{n-1}`. -/
def counterCount {ℓ n : ℕ} (L : Fin (n + 1) → Fin ℓ) : ℕ :=
  (counterHitSet L).card

lemma counterCount_le {ℓ n : ℕ} (L : Fin (n + 1) → Fin ℓ) : counterCount L ≤ n := by
  calc counterCount L
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Fintype.card_fin n

lemma counterCount_eq_zero_iff {ℓ n : ℕ} (L : Fin (n + 1) → Fin ℓ) :
    counterCount L = 0 ↔ ∀ i : Fin n, L i.castSucc ≠ L (Fin.last n) := by
  simp [counterCount, counterHitSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Equation `eq:MC_surprise_representation`: exact conditional i.i.d. representation of the
block Markov chain surprise probability `surpriseProb` for state sequence `X_t = (Y_t, L_t)`. -/
theorem mc_surprise_representation {k ℓ n : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    surpriseProb (blockMarkovLaw k ℓ hk hℓ q hq0 hq1) (fun t ω ↦ ω t) n =
      ∑ L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L},
        counterPathWeight ℓ n L.1 * iidSurpriseProb k (counterCount L.1) q := by
  let μ := blockMarkovLaw k ℓ hk hℓ q hq0 hq1
  let P := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (n + 1)
  have hsur : surpriseProb μ (fun t ω ↦ ω t) n =
      P.real {w : Fin (n + 1) → Fin (k + 1) × Fin ℓ |
        ∀ i : Fin n, w i.castSucc ≠ w (Fin.last n)} := by
    rw [surpriseProb_def]
    have hpre : {ω : ℕ → Fin (k + 1) × Fin ℓ | ∀ i : Fin n, ω i.1 ≠ ω n} =
        (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹'
          {w : Fin (n + 1) → Fin (k + 1) × Fin ℓ | ∀ i : Fin n, w i.castSucc ≠ w (Fin.last n)} := by
      ext ω; simp [Fin.castSucc, Fin.last]
    rw [hpre, measureReal_def, measureReal_def]
    dsimp only [P]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
        (Set.toFinite _).measurableSet]
  rw [hsur, measureReal_finite_eq_sum_filter]
  have hfilt : ∑ w ∈ Finset.univ.filter
        (fun w : Fin (n + 1) → Fin (k + 1) × Fin ℓ ↦ ∀ i : Fin n, w i.castSucc ≠ w (Fin.last n)),
        P.real {w} =
      ∑ z ∈ Finset.univ.filter (fun z : ValidTrajType k ℓ n ↦
        ∀ i : Fin n, decodeValidTraj z i.castSucc ≠ decodeValidTraj z (Fin.last n)),
        P.real {decodeValidTraj z} := by
    have hzero : ∀ w : Fin (n + 1) → Fin (k + 1) × Fin ℓ,
        w ∉ Set.range (Subtype.val ∘ validTrajEquiv k ℓ n) → P.real {w} = 0 := by
      intro w hw
      have hnv : ¬ (IsValidCounterPath ℓ n (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ n k w) := by
        intro h; exact hw ⟨(validTrajEquiv k ℓ n).symm ⟨w, h⟩, by simp⟩
      rw [measureReal_def, prefixLaw_blockMarkovLaw_eq_zero_of_not_valid hk hℓ hq0 hq1 hnv,
        ENNReal.toReal_zero]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun w : Fin (n + 1) → Fin (k + 1) × Fin ℓ ↦
      (IsValidCounterPath ℓ n (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ n k w) ∧
        ∀ i : Fin n, w i.castSucc ≠ w (Fin.last n)))
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩) ?_]
    · refine Finset.sum_bij (fun w hw ↦ (validTrajEquiv k ℓ n).symm
          ⟨w, (Finset.mem_filter.mp hw).2.1⟩) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        intro i
        have hdec : decodeValidTraj ((validTrajEquiv k ℓ n).symm ⟨w, hw.1⟩) = w :=
          congrArg Subtype.val ((validTrajEquiv k ℓ n).apply_symm_apply ⟨w, hw.1⟩)
        have hw_i := hw.2 i
        rw [← hdec] at hw_i
        exact hw_i
      · intro w₁ hw₁ w₂ hw₂ heq
        have h := congrArg (fun z ↦ (validTrajEquiv k ℓ n z).1) heq
        simpa using h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨(validTrajEquiv k ℓ n z).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((validTrajEquiv k ℓ n) z).2, hz⟩, (validTrajEquiv k ℓ n).symm_apply_apply z⟩
      · intro w hw
        have hdec : decodeValidTraj ((validTrajEquiv k ℓ n).symm
            ⟨w, (Finset.mem_filter.mp hw).2.1⟩) = w :=
          congrArg Subtype.val ((validTrajEquiv k ℓ n).apply_symm_apply _)
        rw [hdec]
    · intro w hw_all hw_not
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_all hw_not
      exact hzero w fun ⟨z, hz⟩ ↦ hw_not ⟨hz ▸ ((validTrajEquiv k ℓ n) z).2, hw_all⟩
  rw [hfilt]
  let pL (L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L})
      (Y : Fin (numBlocks L.1) → Fin (k + 1)) : Prop :=
    ∀ i ∈ counterHitSet L.1, Y (blockIndexFin L.1 i.castSucc) ≠ Y (blockIndexFin L.1 (Fin.last n))
  have hdec_iff : ∀ L Y,
      (∀ i : Fin n, decodeValidTraj ⟨L, Y⟩ i.castSucc ≠ decodeValidTraj ⟨L, Y⟩ (Fin.last n)) ↔
        pL L Y := by
    intro L Y
    constructor
    · intro h i hi
      simp only [counterHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      intro hyeq
      exact h i (Prod.ext hyeq hi)
    · intro h i heq
      have hcnt : L.1 i.castSucc = L.1 (Fin.last n) := congrArg Prod.snd heq
      have hlbl : Y (blockIndexFin L.1 i.castSucc) = Y (blockIndexFin L.1 (Fin.last n)) :=
        congrArg Prod.fst heq
      exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcnt⟩) hlbl
  have hsum_sig : ∑ z ∈ Finset.univ.filter (fun z : ValidTrajType k ℓ n ↦
        ∀ i : Fin n, decodeValidTraj z i.castSucc ≠ decodeValidTraj z (Fin.last n)),
        P.real {decodeValidTraj z} =
      ∑ L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L},
        counterPathWeight ℓ n L.1 *
          ∑ Y ∈ Finset.univ.filter (pL L),
            ∏ b : Fin (numBlocks L.1), spikeUniformDist k q (Y b) := by
    rw [Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hp : pL L Y
    · have hp' : ∀ i : Fin n,
          decodeValidTraj ⟨L, Y⟩ i.castSucc ≠ decodeValidTraj ⟨L, Y⟩ (Fin.last n) :=
        (hdec_iff L Y).mpr hp
      rw [ite_eq_left hp', ite_eq_left hp, measureReal_def,
        prefixLaw_blockMarkovLaw_decodeValidTraj hk hℓ hq0 hq1 ⟨L, Y⟩,
        ENNReal.toReal_ofReal (mul_nonneg (counterPathWeight_nonneg L.1)
          (Finset.prod_nonneg fun _ _ ↦ spikeUniformDist_nonneg hq0 hq1 _))]
    · have hp' : ¬ (∀ i : Fin n,
          decodeValidTraj ⟨L, Y⟩ i.castSucc ≠ decodeValidTraj ⟨L, Y⟩ (Fin.last n)) :=
        fun h ↦ hp ((hdec_iff L Y).mp h)
      rw [ite_eq_right hp', ite_eq_right hp]
  rw [hsum_sig]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  congr 1
  let m := counterCount L.1
  let bLast := blockIndexFin L.1 (Fin.last n)
  let e0 : Fin m ≃ {i : Fin n // i ∈ counterHitSet L.1} :=
    (Finset.equivFin (counterHitSet L.1)).symm
  let fHit : Fin m → Fin (numBlocks L.1) := fun j ↦ blockIndexFin L.1 (e0 j).1.castSucc
  have hfHit_inj : Function.Injective fHit := by
    intro j₁ j₂ heq
    apply e0.injective
    apply Subtype.ext
    by_contra hne
    have h1 := (Finset.mem_filter.mp (e0 j₁).2).2
    have h2 := (Finset.mem_filter.mp (e0 j₂).2).2
    have hne_idx : (e0 j₁).1.castSucc ≠ (e0 j₂).1.castSucc :=
      fun h ↦ hne (Fin.castSucc_injective _ h)
    have hne_val : blockIndex L.1 (e0 j₁).1.castSucc ≠ blockIndex L.1 (e0 j₂).1.castSucc :=
      blockIndex_ne_of_counter_eq L.2 hne_idx (h1.trans h2.symm)
    exact hne_val (congrArg Fin.val heq)
  have hfHit_ne_last : ∀ j : Fin m, fHit j ≠ bLast := fun j heq ↦ by
    have hmem := (Finset.mem_filter.mp (e0 j).2).2
    have hne_idx : (e0 j).1.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last _).ne
    have hne_blk := blockIndex_ne_of_counter_eq L.2 hne_idx hmem
    exact hne_blk (congrArg Fin.val heq)
  let hitSet : Finset (Fin (numBlocks L.1)) :=
    insert bLast (Finset.univ.image fHit)
  have hbLast_not_img : bLast ∉ Finset.univ.image fHit := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact hfHit_ne_last j hj
  have hcard_hit : hitSet.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hbLast_not_img,
      Finset.card_image_of_injective _ hfHit_inj, Finset.card_univ, Fintype.card_fin]
  let gHit : Fin (m + 1) → Fin (numBlocks L.1) :=
    Fin.snoc fHit bLast
  have hgHit_inj : Function.Injective gHit := by
    intro a b hab
    by_cases ha : a = Fin.last m
    · by_cases hb : b = Fin.last m
      · exact ha.trans hb.symm
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        have heq : bLast = fHit b' := by simpa [gHit, ha] using hab
        exact absurd heq.symm (hfHit_ne_last b')
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      by_cases hb : b = Fin.last m
      · have heq : fHit a' = bLast := by simpa [gHit, hb] using hab
        exact absurd heq (hfHit_ne_last a')
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        have heq : fHit a' = fHit b' := by simpa [gHit] using hab
        exact congrArg Fin.castSucc (hfHit_inj heq)
  have hgHit_mem : ∀ a : Fin (m + 1), gHit a ∈ hitSet := fun a ↦
    Fin.lastCases (by simp [gHit, hitSet]) (fun a' ↦ Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, by simp [gHit]⟩)) a
  let eHit : Fin (m + 1) ≃ {b : Fin (numBlocks L.1) // b ∈ hitSet} :=
    Equiv.ofBijective (fun a ↦ ⟨gHit a, hgHit_mem a⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ hgHit_inj (congrArg Subtype.val h),
          by rw [Fintype.card_fin, Fintype.card_coe, hcard_hit]⟩)
  let eSplit : Fin (numBlocks L.1) ≃
      (Fin (m + 1) ⊕ {b : Fin (numBlocks L.1) // b ∉ hitSet}) :=
    (Equiv.sumCompl (· ∈ hitSet)).symm.trans (Equiv.sumCongr eHit.symm (Equiv.refl _))
  let eFun : (Fin (numBlocks L.1) → Fin (k + 1)) ≃
      ((Fin (m + 1) → Fin (k + 1)) × ({b : Fin (numBlocks L.1) // b ∉ hitSet} → Fin (k + 1))) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin (k + 1)) eSplit).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hprod_split : ∀ (Y : Fin (numBlocks L.1) → Fin (k + 1)),
      ∏ b : Fin (numBlocks L.1), spikeUniformDist k q (Y b) =
        (∏ j : Fin (m + 1), spikeUniformDist k q ((eFun Y).1 j)) *
          ∏ b : {b : Fin (numBlocks L.1) // b ∉ hitSet},
            spikeUniformDist k q ((eFun Y).2 b) := fun Y ↦ by
    calc ∏ b : Fin (numBlocks L.1), spikeUniformDist k q (Y b)
        = ∏ s : Fin (m + 1) ⊕ {b : Fin (numBlocks L.1) // b ∉ hitSet},
            spikeUniformDist k q (Y (eSplit.symm s)) := (eSplit.symm.prod_comp _).symm
      _ = _ := by rw [Fintype.prod_sum_type]; rfl
  have hp_iff : ∀ Y : Fin (numBlocks L.1) → Fin (k + 1),
      pL L Y ↔ ∀ j : Fin m, (eFun Y).1 j.castSucc ≠ (eFun Y).1 (Fin.last m) := fun Y ↦ by
    have hY_g : ∀ a : Fin (m + 1), (eFun Y).1 a = Y (gHit a) := fun a ↦ by
      have hinv : eSplit.symm (Sum.inl a) = gHit a := by
        dsimp only [eSplit, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
        change (Equiv.sumCompl (· ∈ hitSet)) (Sum.inl (eHit a)) = gHit a
        simp [eHit]
      simpa [eFun] using congrArg Y hinv
    simp_rw [hY_g]
    have hsnoc_last : gHit (Fin.last m) = bLast := by simp [gHit]
    rw [hsnoc_last]
    constructor
    · intro hp j
      have h1 : gHit j.castSucc = blockIndexFin L.1 (e0 j).1.castSucc := by simp [gHit, fHit]
      rw [h1]
      exact hp (e0 j).1 (e0 j).2
    · intro hj i hi
      let j := e0.symm ⟨i, hi⟩
      have hj_eq : gHit j.castSucc = blockIndexFin L.1 i.castSucc := by simp [gHit, fHit, j]
      rw [← hj_eq]
      exact hj j
  rw [Finset.sum_filter]
  have heFun_sum :
      (∑ Y : Fin (numBlocks L.1) → Fin (k + 1),
          if pL L Y then ∏ b : Fin (numBlocks L.1), spikeUniformDist k q (Y b) else 0) =
        ∑ p : (Fin (m + 1) → Fin (k + 1)) ×
            ({b : Fin (numBlocks L.1) // b ∉ hitSet} → Fin (k + 1)),
          if ∀ j : Fin m, p.1 j.castSucc ≠ p.1 (Fin.last m) then
            (∏ j : Fin (m + 1), spikeUniformDist k q (p.1 j)) *
              ∏ b : {b : Fin (numBlocks L.1) // b ∉ hitSet}, spikeUniformDist k q (p.2 b)
          else 0 := by
    refine (Finset.sum_congr rfl fun Y _ ↦ ?_).trans (eFun.sum_comp fun p ↦
      if ∀ j : Fin m, p.1 j.castSucc ≠ p.1 (Fin.last m) then
        (∏ j : Fin (m + 1), spikeUniformDist k q (p.1 j)) *
          ∏ b : {b : Fin (numBlocks L.1) // b ∉ hitSet}, spikeUniformDist k q (p.2 b)
      else 0)
    by_cases hp : pL L Y
    · rw [ite_eq_left hp, ite_eq_left ((hp_iff Y).mp hp), hprod_split Y]
    · rw [ite_eq_right hp, ite_eq_right fun h ↦ hp ((hp_iff Y).mpr h)]
  rw [heFun_sum, Fintype.sum_prod_type]
  have hfactor :
      (∑ y1 : Fin (m + 1) → Fin (k + 1),
        ∑ y2 : {b : Fin (numBlocks L.1) // b ∉ hitSet} → Fin (k + 1),
          if ∀ j : Fin m, y1 j.castSucc ≠ y1 (Fin.last m) then
            (∏ j : Fin (m + 1), spikeUniformDist k q (y1 j)) *
              ∏ b : {b : Fin (numBlocks L.1) // b ∉ hitSet}, spikeUniformDist k q (y2 b)
          else 0) =
      ∑ y1 ∈ Finset.univ.filter (fun y1 : Fin (m + 1) → Fin (k + 1) ↦
          ∀ j : Fin m, y1 j.castSucc ≠ y1 (Fin.last m)),
        ∏ j : Fin (m + 1), spikeUniformDist k q (y1 j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y1 _ ↦ ?_
    split_ifs
    · rw [← Finset.mul_sum,
        sum_prod_spikeUniformDist {b : Fin (numBlocks L.1) // b ∉ hitSet} hk q, mul_one]
    · simp
  rw [hfactor, ← iidSurpriseProb_eq_measureReal hk m hq0 hq1]
  rw [measureReal_finite_eq_sum_filter]
  refine Finset.sum_congr rfl fun y1 _ ↦ ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal (spikeUniformDist_nonneg hq0 hq1 _)]

end PrefixLawAndSurprise

end Papers.arxiv_2609_19529
