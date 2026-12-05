module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.PathEncoding

/-!
# Block Removal and Characterization of `0011`

Formalizes §6 (`Sect.Reverse`) predicates and single-step removal of Miyazawa–Takagi
(arXiv:2605.30806v1):
1. Determinate, indeterminate, removable, and irremovable `01` and `10` blocks (`isRemovableBlock`,
   `isIndeterminateBlock`, `isIrremovableBlock`).
2. Equivalence `noRemovableAndIndeterminate_iff_zeroZeroOneOneProp` (and
   `noRemovable_iff_zeroZeroOneOneProp`) on canonical words.
3. Single-step removal `removeBlockAt`, preservation of `IsCanonWord` and crystal reduction
   (`reduceZeroOne_removeBlockAt`), and `removeBlockAt_insertSpots`.

Confluence, surjectivity, uniqueness, and Figure 6 verification live in `BlockRemovalConfluence`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open Finset

/-! ### 1. Determinate, Indeterminate, Removable, and Irremovable Blocks -/

/-- A `01`-block `B_k` (`1 ≤ k ≤ w.length / 2`) is determinate if `B_{k+1} ≠ B_{01}`. -/
def isDeterminateBlock01 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (false, true) ∧ blockAt a w (k + 1) ≠ (false, true)

theorem isDeterminateBlock01_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isDeterminateBlock01 a w k ↔
      1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (false, true) ∧
        blockAt a w (k + 1) ≠ (false, true) := Iff.rfl

instance instDecidablePredIsDeterminateBlock01 (a : Fin 2) (w : List Bool) :
    DecidablePred (isDeterminateBlock01 a w) := fun k ↦
  inferInstanceAs (Decidable
    (1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (false, true) ∧
      blockAt a w (k + 1) ≠ (false, true)))

/-- A `01`-block `B_k` (`1 ≤ k ≤ w.length / 2`) is indeterminate if `B_{k+1} = B_{01}`. -/
def isIndeterminateBlock01 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (false, true) ∧ blockAt a w (k + 1) = (false, true)

theorem isIndeterminateBlock01_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isIndeterminateBlock01 a w k ↔
      1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (false, true) ∧
        blockAt a w (k + 1) = (false, true) := Iff.rfl

instance instDecidablePredIsIndeterminateBlock01 (a : Fin 2) (w : List Bool) :
    DecidablePred (isIndeterminateBlock01 a w) := fun k ↦
  inferInstanceAs (Decidable
    (1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (false, true) ∧
      blockAt a w (k + 1) = (false, true)))

/-- A `01`-block `B_k` is removable if determinate and `p_{2k+1} = 1 ∨ p_{2k-2} = 0`. -/
def isRemovableBlock01 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  isDeterminateBlock01 a w k ∧ (bitAt a w (2 * k + 1) = true ∨ bitAt a w (2 * k - 2) = false)

theorem isRemovableBlock01_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isRemovableBlock01 a w k ↔
      isDeterminateBlock01 a w k ∧
        (bitAt a w (2 * k + 1) = true ∨ bitAt a w (2 * k - 2) = false) := Iff.rfl

instance instDecidablePredIsRemovableBlock01 (a : Fin 2) (w : List Bool) :
    DecidablePred (isRemovableBlock01 a w) := fun k ↦
  inferInstanceAs (Decidable
    (isDeterminateBlock01 a w k ∧ (bitAt a w (2 * k + 1) = true ∨ bitAt a w (2 * k - 2) = false)))

/-- A `01`-block `B_k` is irremovable if determinate and `p_{2k+1} = 0 ∧ p_{2k-2} = 1`. -/
def isIrremovableBlock01 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  isDeterminateBlock01 a w k ∧ bitAt a w (2 * k + 1) = false ∧ bitAt a w (2 * k - 2) = true

theorem isIrremovableBlock01_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isIrremovableBlock01 a w k ↔
      isDeterminateBlock01 a w k ∧
        bitAt a w (2 * k + 1) = false ∧ bitAt a w (2 * k - 2) = true := Iff.rfl

/-- A `10`-block `B_k` (`1 ≤ k ≤ w.length / 2`) is determinate if `B_{k+1} ≠ B_{10}`. -/
def isDeterminateBlock10 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (true, false) ∧ blockAt a w (k + 1) ≠ (true, false)

theorem isDeterminateBlock10_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isDeterminateBlock10 a w k ↔
      1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (true, false) ∧
        blockAt a w (k + 1) ≠ (true, false) := Iff.rfl

instance instDecidablePredIsDeterminateBlock10 (a : Fin 2) (w : List Bool) :
    DecidablePred (isDeterminateBlock10 a w) := fun k ↦
  inferInstanceAs (Decidable
    (1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (true, false) ∧
      blockAt a w (k + 1) ≠ (true, false)))

/-- A `10`-block `B_k` (`1 ≤ k ≤ w.length / 2`) is indeterminate if `B_{k+1} = B_{10}`. -/
def isIndeterminateBlock10 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (true, false) ∧ blockAt a w (k + 1) = (true, false)

theorem isIndeterminateBlock10_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isIndeterminateBlock10 a w k ↔
      1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (true, false) ∧
        blockAt a w (k + 1) = (true, false) := Iff.rfl

instance instDecidablePredIsIndeterminateBlock10 (a : Fin 2) (w : List Bool) :
    DecidablePred (isIndeterminateBlock10 a w) := fun k ↦
  inferInstanceAs (Decidable
    (1 ≤ k ∧ k ≤ w.length / 2 ∧ blockAt a w k = (true, false) ∧
      blockAt a w (k + 1) = (true, false)))

/-- A `10`-block `B_k` is removable if determinate and `p_{2k+1} = 0 ∨ p_{2k-2} = 1`. -/
def isRemovableBlock10 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  isDeterminateBlock10 a w k ∧ (bitAt a w (2 * k + 1) = false ∨ bitAt a w (2 * k - 2) = true)

theorem isRemovableBlock10_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isRemovableBlock10 a w k ↔
      isDeterminateBlock10 a w k ∧
        (bitAt a w (2 * k + 1) = false ∨ bitAt a w (2 * k - 2) = true) := Iff.rfl

instance instDecidablePredIsRemovableBlock10 (a : Fin 2) (w : List Bool) :
    DecidablePred (isRemovableBlock10 a w) := fun k ↦
  inferInstanceAs (Decidable
    (isDeterminateBlock10 a w k ∧ (bitAt a w (2 * k + 1) = false ∨ bitAt a w (2 * k - 2) = true)))

/-- A `10`-block `B_k` is irremovable if determinate and `p_{2k+1} = 1 ∧ p_{2k-2} = 0`. -/
def isIrremovableBlock10 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  isDeterminateBlock10 a w k ∧ bitAt a w (2 * k + 1) = true ∧ bitAt a w (2 * k - 2) = false

theorem isIrremovableBlock10_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isIrremovableBlock10 a w k ↔
      isDeterminateBlock10 a w k ∧
        bitAt a w (2 * k + 1) = true ∧ bitAt a w (2 * k - 2) = false := Iff.rfl

/-- Combined predicate for an indeterminate block (`01` or `10`) at index `k`. -/
def isIndeterminateBlock (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  isIndeterminateBlock01 a w k ∨ isIndeterminateBlock10 a w k

theorem isIndeterminateBlock_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isIndeterminateBlock a w k ↔
      isIndeterminateBlock01 a w k ∨ isIndeterminateBlock10 a w k := Iff.rfl

instance instDecidablePredIsIndeterminateBlock (a : Fin 2) (w : List Bool) :
    DecidablePred (isIndeterminateBlock a w) := fun k ↦
  inferInstanceAs (Decidable (isIndeterminateBlock01 a w k ∨ isIndeterminateBlock10 a w k))

/-- Combined predicate for a removable block (`01` or `10`) at index `k`. -/
def isRemovableBlock (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  isRemovableBlock01 a w k ∨ isRemovableBlock10 a w k

theorem isRemovableBlock_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isRemovableBlock a w k ↔ isRemovableBlock01 a w k ∨ isRemovableBlock10 a w k := Iff.rfl

instance instDecidablePredIsRemovableBlock (a : Fin 2) (w : List Bool) :
    DecidablePred (isRemovableBlock a w) := fun k ↦
  inferInstanceAs (Decidable (isRemovableBlock01 a w k ∨ isRemovableBlock10 a w k))

theorem bitAt_eq_getElem! (a : Fin 2) (w : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) : bitAt a w j = w[w.length - j]! := by
  rw [bitAt_of_mem a w hj1 hj2, getElem!_pos w (w.length - j) (by omega)]

theorem bitAt_top_zero_even {w : List Bool} {k : ℕ} (hk : w.length < 2 * k) :
    bitAt 0 w (2 * k) = false := by
  rw [bitAt_of_gt 0 w hk, groundBit_pos 0 (by omega)]
  simp only [Fin.val_zero, add_zero, decide_eq_false_iff_not]; omega

theorem bitAt_top_zero_odd {w : List Bool} {k : ℕ} (hk : w.length < 2 * k - 1) :
    bitAt 0 w (2 * k - 1) = true := by
  rw [bitAt_of_gt 0 w hk, groundBit_pos 0 (by omega)]
  simp only [Fin.val_zero, add_zero, decide_eq_true_eq]; omega

theorem bitAt_top_one_even {w : List Bool} {k : ℕ} (hk : w.length < 2 * k) :
    bitAt 1 w (2 * k) = true := by
  rw [bitAt_of_gt 1 w hk, groundBit_pos 1 (by omega)]
  simp only [Fin.val_one, decide_eq_true_eq]; omega

theorem getElem!_append_right' {u v : List Bool} {i : ℕ} (hle : u.length ≤ i) :
    (u ++ v)[i]! = v[i - u.length]! := by
  by_cases hlt : i < u.length + v.length
  · rw [getElem!_pos _ i (by simp only [List.length_append]; omega),
      getElem!_pos _ (i - u.length) (by omega), List.getElem_append_right hle]
  · rw [getElem!_neg _ i (by simp only [List.length_append]; omega),
      getElem!_neg _ (i - u.length) (by omega)]

theorem getLast?_append_eq_of_ne_nil {u v : List Bool} (hv : v ≠ []) :
    (u ++ v).getLast? = v.getLast? := List.getLast?_append_of_ne_nil u hv

private lemma top_block_ne_zero_one {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w)
    (hm : 1 ≤ w.length / 2) : blockAt a w (w.length / 2 + 1) ≠ (false, true) ∨
      blockAt a w (w.length / 2) ≠ (false, true) := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff a w).mp hc
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · right; intro hblk
    have hlen : 2 * (w.length / 2) = w.length := by simp at hmod; omega
    have hb2 : w[0]! = false := by
      have := congrArg Prod.fst hblk
      rw [blockAt_def] at this; dsimp only at this
      rw [bitAt_eq_getElem! 0 w (by omega) (by omega), hlen, Nat.sub_self] at this
      exact this
    have hb1 : w[1]! = true := by
      have := congrArg Prod.snd hblk
      rw [blockAt_def] at this; dsimp only at this
      rw [bitAt_eq_getElem! 0 w (by omega) (by omega),
        show w.length - (2 * (w.length / 2) - 1) = 1 by omega] at this
      exact this
    rcases w with _ | ⟨x, _ | ⟨y, v⟩⟩
    · simp at hm
    · simp at hm
    · change (x :: y :: v)[0]! = false at hb2
      change (x :: y :: v)[1]! = true at hb1
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hb2 hb1
      subst hb2 hb1; exact hno ⟨v, rfl⟩
  · left; intro hblk
    have := congrArg Prod.fst hblk
    rw [blockAt_def] at this; dsimp only at this
    rw [bitAt_top_one_even (by simp at hmod; omega)] at this
    simp at this

private lemma top_block_ne_one_zero {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w)
    (hm : 1 ≤ w.length / 2) : blockAt a w (w.length / 2 + 1) ≠ (true, false) ∨
      blockAt a w (w.length / 2) ≠ (true, false) := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff a w).mp hc
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · left; intro hblk
    have := congrArg Prod.fst hblk
    rw [blockAt_def] at this; dsimp only at this
    rw [bitAt_top_zero_even (by simp at hmod; omega)] at this
    simp at this
  · by_cases htop : blockAt 1 w (w.length / 2 + 1) = (true, false)
    · right; intro hbm
      have hlen : 2 * (w.length / 2) + 1 = w.length := by simp at hmod; omega
      have hw0 : w[0]! = false := by
        have := congrArg Prod.snd htop
        rw [blockAt_def] at this; dsimp only at this
        rw [show 2 * (w.length / 2 + 1) - 1 = w.length by omega,
          bitAt_eq_getElem! 1 w (by omega) le_rfl, Nat.sub_self] at this
        exact this
      have hw1 : w[1]! = true := by
        have := congrArg Prod.fst hbm
        rw [blockAt_def] at this; dsimp only at this
        rw [bitAt_eq_getElem! 1 w (by omega) (by omega),
          show w.length - 2 * (w.length / 2) = 1 by omega] at this
        exact this
      rcases w with _ | ⟨x, _ | ⟨y, v⟩⟩
      · simp at hm
      · simp at hm
      · change (x :: y :: v)[0]! = false at hw0
        change (x :: y :: v)[1]! = true at hw1
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hw0 hw1
        subst hw0 hw1; exact hno ⟨v, rfl⟩
    · exact Or.inl htop

/-- Every indeterminate block on a canonical word guarantees a removable block at the top of its
maximal contiguous run. -/
theorem exists_removable_of_exists_indeterminate {a : Fin 2} {w : List Bool}
    (hc : IsCanonWord a w) (hind : ∃ k, isIndeterminateBlock a w k) :
    ∃ k', isRemovableBlock a w k' := by
  have step : ∀ (blk : Bool × Bool) (k : ℕ), 1 ≤ k → k ≤ w.length / 2 →
      blockAt a w k = blk → blockAt a w (k + 1) = blk →
      (blockAt a w (w.length / 2 + 1) ≠ blk ∨ blockAt a w (w.length / 2) ≠ blk) →
      ∃ k', 1 ≤ k' ∧ k' ≤ w.length / 2 ∧ blockAt a w k' = blk ∧
        blockAt a w (k' + 1) ≠ blk ∧ 2 ≤ k' ∧ blockAt a w (k' - 1) = blk := by
    intro blk k hk1 hkm hbk hbk1 htop
    let m := w.length / 2
    let S := (Ico k (m + 1)).filter fun j ↦
      ∀ t : Fin (j + 1), k ≤ t.1 → blockAt a w t.1 = blk
    have hltm : k < m := by
      by_contra hlt; have hkm_eq : k = m := by omega
      subst hkm_eq; rcases htop with h | h <;> [exact h hbk1; exact h hbk]
    have hk1' : k + 1 ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun t ht ↦ by
      rcases (by omega : t.1 = k ∨ t.1 = k + 1) with h | h <;> simp [h, hbk, hbk1]⟩
    let k' := S.max' ⟨k + 1, hk1'⟩
    have hk'S := Finset.max'_mem S ⟨k + 1, hk1'⟩
    rw [mem_filter, mem_Ico] at hk'S
    have hle : k + 1 ≤ k' := Finset.le_max' S (k + 1) hk1'
    refine ⟨k', by omega, by omega, hk'S.2 ⟨k', by omega⟩ (by dsimp; omega), ?_,
      by omega, hk'S.2 ⟨k' - 1, by omega⟩ (by dsimp; omega)⟩
    intro heq; by_cases hk'm : k' = m
    · have heq' : blockAt a w (m + 1) = blk := hk'm ▸ heq
      have hkm' : blockAt a w m = blk := hk'S.2 ⟨m, by omega⟩ (by dsimp; omega)
      rcases htop with h | h <;> [exact h heq'; exact h hkm']
    · have hk'1S : k' + 1 ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun t ht ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp t.isLt with hlt | heqt
        · exact hk'S.2 ⟨t.1, hlt⟩ ht
        · rw [heqt]; exact heq⟩
      have := Finset.le_max' S (k' + 1) hk'1S; omega
  rcases hind with ⟨k, h01 | h10⟩
  · obtain ⟨hk1, hkm, hbk, hbk1⟩ := (isIndeterminateBlock01_def a w k).mp h01
    obtain ⟨k', hk1', hkm', hbk', hne', _, hprev⟩ := step (false, true) k hk1 hkm hbk hbk1
      (top_block_ne_zero_one hc (by omega))
    refine ⟨k', Or.inl ⟨⟨hk1', hkm', hbk', hne'⟩, Or.inr ?_⟩⟩
    rw [blockAt_def] at hprev
    simpa [show 2 * (k' - 1) = 2 * k' - 2 by omega] using congrArg Prod.fst hprev
  · obtain ⟨hk1, hkm, hbk, hbk1⟩ := (isIndeterminateBlock10_def a w k).mp h10
    obtain ⟨k', hk1', hkm', hbk', hne', _, hprev⟩ := step (true, false) k hk1 hkm hbk hbk1
      (top_block_ne_one_zero hc (by omega))
    refine ⟨k', Or.inr ⟨⟨hk1', hkm', hbk', hne'⟩, Or.inr ?_⟩⟩
    rw [blockAt_def] at hprev
    simpa [show 2 * (k' - 1) = 2 * k' - 2 by omega] using congrArg Prod.fst hprev

/-- No removable or indeterminate blocks implies `ZeroZeroOneOneProp` on canonical words. -/
theorem zeroZeroOneOneProp_of_no_removable_no_indeterminate {a : Fin 2} {w : List Bool}
    (hc : IsCanonWord a w) (hnoR : ∀ k, ¬ isRemovableBlock a w k)
    (hnoI : ∀ k, ¬ isIndeterminateBlock a w k) : ZeroZeroOneOneProp w := by
  obtain ⟨hmod, hnop⟩ := (isCanonWord_iff a w).mp hc
  let m := w.length / 2
  have hlen : w.length = 2 * m + a.val := by have := a.isLt; omega
  rw [zeroZeroOneOneProp_def]; intro i hi h0 h1
  have hipos : 0 < i := by
    by_contra hi0; obtain rfl : i = 0 := by omega
    rcases w with _ | ⟨x, _ | ⟨y, v⟩⟩
    · simp at hi
    · simp at hi
    · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h0 h1
      exact hnop ⟨v, h0 ▸ h1 ▸ rfl⟩
  let j := w.length - i
  have hj_bounds : 2 ≤ j ∧ j ≤ w.length - 1 := by omega
  have hpj : bitAt a w j = false := by
    rw [bitAt_eq_getElem! a w (by omega) (by omega), show w.length - j = i by omega]; exact h0
  have hpj1 : bitAt a w (j - 1) = true := by
    rw [bitAt_eq_getElem! a w (by omega) (by omega), show w.length - (j - 1) = i + 1 by omega]
    exact h1
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · let k := j / 2
    have hkj : 2 * k = j := by omega
    have hkm : 1 ≤ k ∧ k ≤ m := by have := a.isLt; omega
    have hblk : blockAt a w k = (false, true) := by
      rw [blockAt_def, hkj, show j - 1 = j - 1 by rfl, hpj, hpj1]
    have hdet : isDeterminateBlock01 a w k :=
      ⟨hkm.1, hkm.2, hblk, fun h ↦ hnoI k (Or.inl ⟨hkm.1, hkm.2, hblk, h⟩)⟩
    have hnot_cond2 : ¬ (bitAt a w (2 * k + 1) = true ∨ bitAt a w (2 * k - 2) = false) :=
      fun h ↦ hnoR k (Or.inl ⟨hdet, h⟩)
    have hp_prev : bitAt a w (2 * k + 1) = false := by
      by_contra hb; exact hnot_cond2 (Or.inl (Bool.eq_true_of_not_eq_false hb))
    have hp_next : bitAt a w (2 * k - 2) = true := by
      by_contra hb; exact hnot_cond2 (Or.inr (Bool.eq_false_iff.mpr hb))
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      rw [hk1, show 2 * 1 - 2 = 0 by rfl, bitAt_zero] at hp_next; simp at hp_next
    refine ⟨hipos, by omega, ?_, ?_⟩
    · rw [show i - 1 = w.length - (2 * k + 1) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hp_prev
    · rw [show i + 2 = w.length - (2 * k - 2) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hp_next
  · let k := (j + 1) / 2
    have hkj : 2 * k - 1 = j := by omega
    have hkm : 2 ≤ k ∧ k ≤ m := by have := a.isLt; omega
    have hp_prev : bitAt a w (2 * k) = false := by
      by_contra hb
      have hxt : bitAt a w (2 * k) = true := Bool.eq_true_of_not_eq_false hb
      have hbk : blockAt a w k = (true, false) := by rw [blockAt_def, hkj, hxt, hpj]
      have hdet : isDeterminateBlock10 a w k :=
        ⟨by omega, hkm.2, hbk, fun h ↦ hnoI k (Or.inr ⟨by omega, hkm.2, hbk, h⟩)⟩
      exact hnoR k (Or.inr ⟨hdet, Or.inr (by rw [show 2 * k - 2 = j - 1 by omega]; exact hpj1)⟩)
    have hp_next : bitAt a w (2 * k - 3) = true := by
      by_contra hb
      have hxf : bitAt a w (2 * k - 3) = false := Bool.eq_false_iff.mpr hb
      have hbk1 : blockAt a w (k - 1) = (true, false) := by
        rw [blockAt_def, show 2 * (k - 1) - 1 = 2 * k - 3 by omega,
          show 2 * (k - 1) = j - 1 by omega, hpj1, hxf]
      have hdet1 : isDeterminateBlock10 a w (k - 1) :=
        ⟨by omega, by omega, hbk1, fun h ↦ hnoI (k - 1) (Or.inr ⟨by omega, by omega, hbk1, h⟩)⟩
      exact hnoR (k - 1)
        (Or.inr ⟨hdet1, Or.inl (by rw [show 2 * (k - 1) + 1 = j by omega]; exact hpj)⟩)
    refine ⟨hipos, by omega, ?_, ?_⟩
    · rw [show i - 1 = w.length - (2 * k) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hp_prev
    · rw [show i + 2 = w.length - (2 * k - 3) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hp_next

private lemma no_removable_no_indeterminate_of_zeroZeroOneOneProp {a : Fin 2} {w : List Bool}
    (hw : w.length % 2 = a.val) (hz : ZeroZeroOneOneProp w) :
    (∀ k, ¬ isRemovableBlock a w k) ∧ (∀ k, ¬ isIndeterminateBlock a w k) := by
  have hlen : w.length = 2 * (w.length / 2) + a.val := by have := a.isLt; omega
  have h01 : ∀ k, 1 ≤ k → k ≤ w.length / 2 → blockAt a w k = (false, true) →
      bitAt a w (2 * k + 1) = false ∧ bitAt a w (2 * k - 2) = true := fun k hk1 hkm hblk ↦ by
    rw [blockAt_def] at hblk
    let i := w.length - 2 * k
    have hi1 : i + 1 < w.length := by omega
    have hw0 : w[i]! = false := by
      rw [show i = w.length - 2 * k from rfl, ← bitAt_eq_getElem! a w (by omega) (by omega)]
      exact congrArg Prod.fst hblk
    have hw1 : w[i + 1]! = true := by
      rw [show i + 1 = w.length - (2 * k - 1) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]
      exact congrArg Prod.snd hblk
    obtain ⟨_, _, hprev, hnext⟩ := (zeroZeroOneOneProp_def w).mp hz i hi1 hw0 hw1
    exact ⟨by rw [bitAt_eq_getElem! a w (by omega) (by omega),
        show w.length - (2 * k + 1) = i - 1 by omega]; exact hprev,
      by rw [bitAt_eq_getElem! a w (by omega) (by omega),
        show w.length - (2 * k - 2) = i + 2 by omega]; exact hnext⟩
  have h10_right : ∀ k, 1 ≤ k → k ≤ w.length / 2 → blockAt a w k = (true, false) →
      bitAt a w (2 * k - 2) = false := fun k hk1 hkm hblk ↦ by
    rw [blockAt_def] at hblk
    by_contra hb
    have hxt : bitAt a w (2 * k - 2) = true := Bool.eq_true_of_not_eq_false hb
    have hk2 : 2 ≤ k := by
      by_contra hlt; obtain rfl : k = 1 := by omega
      rw [show 2 * 1 - 2 = 0 by rfl, bitAt_zero] at hxt; simp at hxt
    let i := w.length - (2 * k - 1)
    have h0 : w[i]! = false := by
      rw [show i = w.length - (2 * k - 1) from rfl, ← bitAt_eq_getElem! a w (by omega) (by omega)]
      exact congrArg Prod.snd hblk
    have h1 : w[i + 1]! = true := by
      rw [show i + 1 = w.length - (2 * k - 2) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]
      exact hxt
    have hprev := ((zeroZeroOneOneProp_def w).mp hz i (by omega) h0 h1).2.2.1
    rw [show i - 1 = w.length - (2 * k) by omega,
      ← bitAt_eq_getElem! a w (by omega) (by omega)] at hprev
    have hf := congrArg Prod.fst hblk; dsimp only at hf; rw [hf] at hprev; simp at hprev
  have h10_left : ∀ k, 1 ≤ k → k ≤ w.length / 2 → blockAt a w k = (true, false) →
      bitAt a w (2 * k + 1) = true := fun k hk1 hkm hblk ↦ by
    rw [blockAt_def] at hblk
    by_contra hb
    have hxf : bitAt a w (2 * k + 1) = false := Bool.eq_false_iff.mpr hb
    by_cases hk_top : 2 * k + 1 ≤ w.length
    · let i := w.length - (2 * k + 1)
      have h0 : w[i]! = false := by
        rw [show i = w.length - (2 * k + 1) from rfl, ← bitAt_eq_getElem! a w (by omega) hk_top]
        exact hxf
      have h1 : w[i + 1]! = true := by
        rw [show i + 1 = w.length - (2 * k) by omega, ← bitAt_eq_getElem! a w (by omega) (by omega)]
        exact congrArg Prod.fst hblk
      have hnext := ((zeroZeroOneOneProp_def w).mp hz i (by omega) h0 h1).2.2.2
      rw [show i + 2 = w.length - (2 * k - 1) by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)] at hnext
      have hs := congrArg Prod.snd hblk; dsimp only at hs; rw [hs] at hnext; simp at hnext
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
          bitAt_top_zero_odd (by omega)] at hxf
        simp at hxf
      · simp at hk_top; omega
  refine ⟨fun k hr ↦ ?_, fun k hi ↦ ?_⟩
  · rcases hr with ⟨⟨hk1, hkm, hblk, _⟩, hc2⟩ | ⟨⟨hk1, hkm, hblk, _⟩, hc2⟩
    · obtain ⟨hp1, hn0⟩ := h01 k hk1 hkm hblk
      rcases hc2 with h | h <;> [rw [hp1] at h; rw [hn0] at h] <;> simp at h
    · have hr0 := h10_right k hk1 hkm hblk; have hl1 := h10_left k hk1 hkm hblk
      rcases hc2 with h | h <;> [rw [hl1] at h; rw [hr0] at h] <;> simp at h
  · rcases hi with ⟨hk1, hkm, hblk, hblk1⟩ | ⟨hk1, hkm, hblk, hblk1⟩
    · have hp1 := (h01 k hk1 hkm hblk).1
      have h2 := congrArg Prod.snd hblk1; rw [blockAt_def] at h2; dsimp only at h2
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hp1] at h2; simp at h2
    · have hl1 := h10_left k hk1 hkm hblk
      have h2 := congrArg Prod.snd hblk1; rw [blockAt_def] at h2; dsimp only at h2
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hl1] at h2; simp at h2

/-- Fundamental §6 equivalence: a canonical word has neither removable nor indeterminate blocks
if and only if every `01` appears inside `0011`. -/
theorem noRemovableAndIndeterminate_iff_zeroZeroOneOneProp {a : Fin 2} {w : List Bool}
    (hc : IsCanonWord a w) :
    ((∀ k, ¬ isRemovableBlock a w k) ∧ (∀ k, ¬ isIndeterminateBlock a w k)) ↔
      ZeroZeroOneOneProp w :=
  ⟨fun ⟨hR, hI⟩ ↦ zeroZeroOneOneProp_of_no_removable_no_indeterminate hc hR hI,
   fun hz ↦ no_removable_no_indeterminate_of_zeroZeroOneOneProp ((isCanonWord_iff a w).mp hc).1 hz⟩

/-- Simplified §6 equivalence: a canonical word has no removable blocks iff it satisfies
`ZeroZeroOneOneProp`. -/
theorem noRemovable_iff_zeroZeroOneOneProp {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w) :
    (∀ k, ¬ isRemovableBlock a w k) ↔ ZeroZeroOneOneProp w :=
  ⟨fun hR ↦ zeroZeroOneOneProp_of_no_removable_no_indeterminate hc hR
     fun _ hI ↦ let ⟨_, hr⟩ := exists_removable_of_exists_indeterminate hc ⟨_, hI⟩; hR _ hr,
   fun hz ↦ (no_removable_no_indeterminate_of_zeroZeroOneOneProp
     ((isCanonWord_iff a w).mp hc).1 hz).1⟩

/-! ### 2. Single-Step Block Removal `removeBlockAt` and Invariants -/

/-- Deletes block `B_k` (positions `w.length - 2k` and `w.length - 2k + 1`) from `w`. -/
def removeBlockAt (w : List Bool) (k : ℕ) : List Bool :=
  w.take (w.length - 2 * k) ++ w.drop (w.length - 2 * (k - 1))

theorem removeBlockAt_def (w : List Bool) (k : ℕ) :
    removeBlockAt w k = w.take (w.length - 2 * k) ++ w.drop (w.length - 2 * (k - 1)) := (rfl)

theorem removeBlockAt_length {w : List Bool} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    (removeBlockAt w k).length + 2 = w.length := by
  rw [removeBlockAt_def, List.length_append, List.length_take, List.length_drop]; omega

theorem removeBlockAt_splice {a : Fin 2} {w : List Bool} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    let u := w.take (w.length - 2 * k)
    let v := w.drop (w.length - 2 * (k - 1))
    w = u ++ [bitAt a w (2 * k), bitAt a w (2 * k - 1)] ++ v ∧
      removeBlockAt w k = u ++ v ∧
      v.length = 2 * (k - 1) := by
  dsimp only
  have h1 : w.length - 2 * k < w.length := by omega
  have h2 : w.length - 2 * k + 1 < w.length := by omega
  have htake : w.take (w.length - 2 * k) ++
      [w[w.length - 2 * k], w[w.length - 2 * k + 1]] ++
      w.drop (w.length - 2 * (k - 1)) = w := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [show w.length - 2 * (k - 1) = w.length - 2 * k + 1 + 1 by omega,
      List.getElem_cons_drop h2, List.getElem_cons_drop h1, List.take_append_drop]
  have hb0 : bitAt a w (2 * k) = w[w.length - 2 * k] := bitAt_of_mem a w (by omega) (by omega)
  have hb1 : bitAt a w (2 * k - 1) = w[w.length - 2 * k + 1] := by
    rw [bitAt_of_mem a w (by omega) (by omega)]
    congr 1; omega
  refine ⟨?_, rfl, by rw [List.length_drop]; omega⟩
  rw [hb0, hb1]; exact htake.symm

theorem removeBlockAt_of_splice {u x v : List Bool} {k : ℕ} (hx : x.length = 2)
    (hk : v.length = 2 * (k - 1)) (hk1 : 1 ≤ k) :
    removeBlockAt (u ++ x ++ v) k = u ++ v := by
  have hlen : (u ++ x ++ v).length = u.length + 2 + v.length := by
    simp only [List.length_append, hx]
  rw [removeBlockAt_def,
    show (u ++ x ++ v).length - 2 * k = u.length by omega,
    show (u ++ x ++ v).length - 2 * (k - 1) = (u ++ x).length by simp [hx, hk]; omega]
  congr 1
  · rw [List.append_assoc u x v, List.take_left]
  · exact List.drop_left

theorem isRemovableBlock_splice_iff {a : Fin 2} {u : List Bool} {x y : Bool} {v : List Bool}
    (hv : v.length % 2 = 0) (hu : u.length % 2 = a.val) :
    let k := v.length / 2 + 1
    let w := u ++ [x, y] ++ v
    (isRemovableBlock01 a w k ↔ (x, y) = (false, true) ∧
      blockAt a w (k + 1) ≠ (false, true) ∧
      (bitAt a w (2 * k + 1) = true ∨ bitAt a w (2 * k - 2) = false)) ∧
    (isRemovableBlock10 a w k ↔ (x, y) = (true, false) ∧
      blockAt a w (k + 1) ≠ (true, false) ∧
      (bitAt a w (2 * k + 1) = false ∨ bitAt a w (2 * k - 2) = true)) := by
  dsimp only
  have hlen : (u ++ [x, y] ++ v).length = u.length + 2 + v.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hk1 : 1 ≤ v.length / 2 + 1 := by omega
  have hkm : v.length / 2 + 1 ≤ (u ++ [x, y] ++ v).length / 2 := by omega
  have hblk : blockAt a (u ++ [x, y] ++ v) (v.length / 2 + 1) = (x, y) := by
    rw [blockAt_def, bitAt_eq_getElem! a _ (by omega) (by omega),
      bitAt_eq_getElem! a _ (by omega) (by omega),
      show (u ++ [x, y] ++ v).length - 2 * (v.length / 2 + 1) = u.length by omega,
      show (u ++ [x, y] ++ v).length - (2 * (v.length / 2 + 1) - 1) = u.length + 1 by omega]
    rw [List.append_assoc, getElem!_append_right' le_rfl,
      getElem!_append_right' (Nat.le_succ _), Nat.sub_self,
      show u.length + 1 - u.length = 1 by omega]; rfl
  simp only [isRemovableBlock01_def, isDeterminateBlock01_def, isRemovableBlock10_def,
    isDeterminateBlock10_def, hblk, hk1, hkm, true_and, and_assoc]

theorem isCanonWord_removeBlockAt {a : Fin 2} {w : List Bool} {k : ℕ}
    (hc : IsCanonWord a w) (hrem : isRemovableBlock a w k) :
    IsCanonWord a (removeBlockAt w k) := by
  have hk1 : 1 ≤ k := by rcases hrem with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  have hkm : k ≤ w.length / 2 := by
    rcases hrem with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩ <;> exact h
  have ⟨hmod, hnop⟩ := (isCanonWord_iff a w).mp hc
  obtain ⟨hsp, hrem_eq, hvlen⟩ := removeBlockAt_splice (a := a) hk1 hkm
  set u := w.take (w.length - 2 * k); set v := w.drop (w.length - 2 * (k - 1))
  have hlen_rem := removeBlockAt_length hk1 hkm
  refine (isCanonWord_iff a _).mpr ⟨by omega, ?_⟩
  rw [hrem_eq]; rintro ⟨t, ht⟩
  rcases hu_eq : u with _ | ⟨x₀, _ | ⟨x₁, u'⟩⟩
  · have hm : w.length - 2 * k = 0 := by
      have := congrArg List.length hu_eq; simp [u] at this; omega
    obtain rfl : a = 0 := Fin.ext (by have := a.isLt; omega)
    have hkm' : k = w.length / 2 := by omega
    have hb21 : bitAt 0 w (2 * k + 1) = true := by
      rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega, bitAt_top_zero_odd (by omega)]
    rcases hrem with ⟨⟨_, _, hblk, _⟩, _⟩ | ⟨⟨_, _, hblk, _⟩, h10⟩
    · rw [hu_eq, List.nil_append] at hsp
      rw [blockAt_def] at hblk
      have hfst : bitAt 0 w (2 * k) = false := congrArg Prod.fst hblk
      have hsnd : bitAt 0 w (2 * k - 1) = true := congrArg Prod.snd hblk
      rw [hfst, hsnd] at hsp; exact hnop ⟨v, by simpa using hsp.symm⟩
    · rw [hu_eq, List.nil_append] at ht
      rcases v with _ | ⟨y₀, _ | ⟨y₁, v'⟩⟩
      · simp at ht
      · simp at ht
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        have hft : y₀ = false := ht.1.symm
        have hb22 : bitAt 0 w (2 * k - 2) = false := by
          have hk2 : 2 ≤ k := by
            by_contra hlt; obtain rfl : k = 1 := by omega
            simp at hvlen
          rw [bitAt_eq_getElem! 0 w (by omega) (by omega),
            show w.length - (2 * k - 2) = 2 by omega, hsp, hu_eq]
          simp [hft]
        rcases h10 with h | h <;> [rw [hb21] at h; rw [hb22] at h] <;> simp at h
  · have hulen : (w.take (w.length - 2 * k)).length = 1 := by
      have := congrArg List.length hu_eq; simpa [u] using this
    have hulen' : w.length - 2 * k = 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)] at hulen; exact hulen
    obtain rfl : a = 1 := Fin.ext (by have := a.isLt; omega)
    rw [hu_eq] at ht
    rcases v with _ | ⟨y₀, v'⟩
    · have := congrArg List.length ht; simp at this
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      have hx₀ : x₀ = false := ht.1.symm
      have hy₀ : y₀ = true := ht.2.1.symm
      have hb21 : bitAt 1 w (2 * k + 1) = false := by
        rw [bitAt_eq_getElem! 1 w (by omega) (by omega),
          show w.length - (2 * k + 1) = 0 by omega, hsp, hu_eq]
        simp [hx₀]
      have hb22 : bitAt 1 w (2 * k - 2) = true := by
        have hk2 : 2 ≤ k := by
          by_contra hlt; obtain rfl : k = 1 := by omega
          simp at hvlen
        rw [bitAt_eq_getElem! 1 w (by omega) (by omega),
          show w.length - (2 * k - 2) = 3 by omega, hsp, hu_eq]
        simp [hy₀]
      rcases hrem with ⟨⟨_, _, _, _⟩, h01⟩ | ⟨⟨_, _, hblk, _⟩, _⟩
      · rcases h01 with h | h <;> [rw [hb21] at h; rw [hb22] at h] <;> simp at h
      · rw [blockAt_def] at hblk
        have hfst : bitAt 1 w (2 * k) = true := congrArg Prod.fst hblk
        rw [hfst] at hsp
        exact hnop ⟨[bitAt 1 w (2 * k - 1)] ++ (y₀ :: v'),
          by simpa [hu_eq, hx₀] using hsp.symm⟩
  · rw [hu_eq] at ht
    simp only [List.cons_append, List.cons.injEq] at ht
    have hpref : x₀ = false ∧ x₁ = true := ⟨ht.1.symm, ht.2.1.symm⟩
    have hsp' : w = (x₀ :: x₁ :: u') ++ [bitAt a w (2 * k), bitAt a w (2 * k - 1)] ++ v :=
      hu_eq ▸ hsp
    rw [hpref.1, hpref.2] at hsp'
    exact hnop ⟨u' ++ [bitAt a w (2 * k), bitAt a w (2 * k - 1)] ++ v, by simpa using hsp'.symm⟩

theorem reduceZeroOne_removeBlockAt {a : Fin 2} {w : List Bool} {k : ℕ}
    (hrem : isRemovableBlock a w k) :
    reduceZeroOne (removeBlockAt w k) = reduceZeroOne w := by
  have hk1 : 1 ≤ k := by rcases hrem with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  have hkm : k ≤ w.length / 2 := by
    rcases hrem with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩ <;> exact h
  obtain ⟨hsp, hrem_eq, hvlen⟩ := removeBlockAt_splice (a := a) hk1 hkm
  set u := w.take (w.length - 2 * k); set v := w.drop (w.length - 2 * (k - 1))
  rw [hrem_eq]; conv_rhs => rw [hsp]
  rcases hrem with ⟨⟨_, _, hblk, _⟩, _⟩ | ⟨⟨_, _, hblk, hdet⟩, h10⟩
  · rw [blockAt_def] at hblk; obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hblk
    rw [hfst, hsnd, reduceZeroOne_middle_zero_one]
  · rw [blockAt_def] at hblk; obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hblk
    rw [hfst, hsnd]
    rcases h10 with hleft | hright
    · have hunnil : u ≠ [] := by
        intro hu0
        have hu_len : w.length - 2 * k = 0 := by
          have := congrArg List.length (show w.take (w.length - 2 * k) = [] from hu0)
          simp at this; omega
        have hgt : w.length < 2 * k + 1 := by omega
        rw [bitAt_of_gt a w hgt, groundBit_pos a (by omega)] at hleft
        have hlen_w : w.length = 2 + 2 * (k - 1) := by
          have h1 := congrArg List.length hsp
          simp only [hu0, List.nil_append, List.length_append, List.length_cons,
            List.length_nil, hvlen] at h1
          exact h1
        have hlen_eq : w.length = 2 * k := by omega
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
        · simp at hleft
        · exfalso; apply hdet
          rw [blockAt_def, bitAt_top_one_even (by omega),
            bitAt_of_gt 1 w (by omega), groundBit_pos 1 (by omega)]
          simp [show (2 * (k + 1) - 1 + 1) % 2 = 0 by omega]
      rcases hrev : u.reverse with _ | ⟨x, urev⟩
      · exact absurd (by simpa using congrArg List.reverse hrev) hunnil
      · have hu_snoc : u = urev.reverse ++ [x] := by simpa using congrArg List.reverse hrev
        set u' := urev.reverse
        have hx : x = false := by
          have hu_len : u.length = u'.length + 1 := by rw [hu_snoc]; simp
          have hu_take : w.length - 2 * k = u'.length + 1 := by
            have : u.length = w.length - 2 * k := by
              rw [List.length_take, Nat.min_eq_left (by omega)]
            omega
          rw [bitAt_eq_getElem! a w (by omega) (by omega),
            show w.length - (2 * k + 1) = u'.length by omega, hsp] at hleft
          rw [hu_snoc, List.append_assoc, List.append_assoc u' [x],
            getElem!_append_right' le_rfl, Nat.sub_self] at hleft
          exact hleft
        subst hx
        have hcat : (u' ++ [false]) ++ [true, false] ++ v =
            u' ++ [false, true] ++ ([false] ++ v) := by simp [List.append_assoc]
        rw [hu_snoc, hcat, reduceZeroOne_middle_zero_one, ← List.append_assoc]
    · have hk2 : 2 ≤ k := by
        by_contra hlt; obtain rfl : k = 1 := by omega
        rw [show 2 * 1 - 2 = 0 by rfl, bitAt_zero] at hright; simp at hright
      have hvnil : v ≠ [] := by intro hv0; rw [hv0] at hvlen; simp at hvlen; omega
      obtain ⟨y, v', hv_cons⟩ := List.exists_cons_of_ne_nil hvnil
      have hlen_w : w.length = u.length + 2 + v.length := by
        have := congrArg List.length hsp
        simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
      have hy : y = true := by
        rw [bitAt_eq_getElem! a w (by omega) (by omega),
          show w.length - (2 * k - 2) = u.length + 2 by omega, hsp, hv_cons,
          List.append_assoc u [bitAt a w (2 * k), bitAt a w (2 * k - 1)],
          getElem!_append_right' (by simp), show u.length + 2 - u.length = 2 by omega] at hright
        exact hright
      subst hy
      have hcat : u ++ [true, false] ++ (true :: v') =
          (u ++ [true]) ++ [false, true] ++ v' := by simp [List.append_assoc]
      rw [hv_cons, hcat, reduceZeroOne_middle_zero_one]; simp [List.append_assoc]

/-! ### 3. Structure of `insertSpots`, `removeBlockAt_insertSpots`, and Confluence -/

private lemma repeatPair_split_pair {A B x y : Bool} :
    ∀ {n : ℕ} {G₁ G₂ : List Bool}, G₁.length % 2 = 0 →
      repeatPair A B n = G₁ ++ [x, y] ++ G₂ →
      0 < n ∧ (x, y) = (A, B) ∧ G₁ ++ G₂ = repeatPair A B (n - 1)
  | 0, G₁, G₂, _, h => by cases G₁ <;> simp at h
  | n + 1, [], G₂, _, h => by
    simp only [repeatPair_succ, List.nil_append] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.succ_pos n, rfl, by simp⟩
  | n + 1, [_], G₂, hm, _ => by simp at hm
  | n + 1, g₀ :: g₁ :: G₁, G₂, hm, h => by
    simp only [repeatPair_succ, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, hrest⟩
    obtain ⟨hn, hxy, hsum⟩ := repeatPair_split_pair (by simp at hm ⊢; omega) hrest
    refine ⟨Nat.succ_pos n, hxy, ?_⟩
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, repeatPair_succ, List.cons_append,
      List.cons_append, hsum]

theorem even_split_append {L R G₁ G₂ : List Bool}
    (hL : L.length % 2 = 0) (hG : G₁.length % 2 = 0) (heq : L ++ R = G₁ ++ G₂) :
    (∃ L', L = G₁ ++ L' ∧ G₂ = L' ++ R ∧ L'.length % 2 = 0) ∨
      (∃ R', G₁ = L ++ R' ∧ R = R' ++ G₂ ∧ R'.length % 2 = 0) := by
  rcases List.append_eq_append_iff.mp heq with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · have hlen : L.length + s.length = G₁.length := by rw [hs1, List.length_append]
    exact Or.inr ⟨s, hs1, hs2, by omega⟩
  · have hlen : G₁.length + s.length = L.length := by rw [hs1, List.length_append]
    exact Or.inl ⟨s, hs1, hs2, by omega⟩

theorem even_split_pair {L R G₁ G₂ : List Bool} {x y : Bool}
    (hL : L.length % 2 = 0) (hG : G₁.length % 2 = 0) (heq : L ++ R = G₁ ++ [x, y] ++ G₂) :
    (∃ L'', L = G₁ ++ [x, y] ++ L'' ∧ G₂ = L'' ++ R ∧ L''.length % 2 = 0) ∨
      (∃ R', G₁ = L ++ R' ∧ R = R' ++ [x, y] ++ G₂ ∧ R'.length % 2 = 0) := by
  rw [List.append_assoc G₁ [x, y] G₂] at heq
  rcases even_split_append hL hG heq with ⟨L', rfl, hL', hL'm⟩ | ⟨R', rfl, hR', hR'm⟩
  · rcases L' with _ | ⟨a, _ | ⟨b, L''⟩⟩
    · exact Or.inr ⟨[], by simp, by simpa using hL'.symm, rfl⟩
    · simp at hL'm
    · simp only [List.cons_append, List.cons.injEq] at hL'
      rcases hL' with ⟨rfl, rfl, hrest⟩
      exact Or.inl ⟨L'', by simp [List.append_assoc], hrest, by simp at hL'm ⊢; omega⟩
  · exact Or.inr ⟨R', rfl, by simpa [List.append_assoc] using hR', hR'm⟩

theorem repeatPair_split {A B : Bool} :
    ∀ {n : ℕ} {P₁ P₂ : List Bool}, P₁.length % 2 = 0 →
      repeatPair A B n = P₁ ++ P₂ →
      ∃ n₁ n₂, n₁ + n₂ = n ∧ P₁ = repeatPair A B n₁ ∧ P₂ = repeatPair A B n₂
  | 0, [], [], _, _ => ⟨0, 0, rfl, by simp, by simp⟩
  | 0, _ :: _, _, _, h => by simp at h
  | 0, [], _ :: _, _, h => by simp at h
  | n + 1, [], P₂, _, h => ⟨0, n + 1, Nat.zero_add _, by simp, h.symm⟩
  | n + 1, [p₀], _, hp, _ => by simp at hp
  | n + 1, p₀ :: p₁ :: P₁, P₂, hp, h => by
    simp only [repeatPair_succ, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, hrest⟩
    obtain ⟨n₁, n₂, hsum, ih1, ih2⟩ := repeatPair_split (by simp at hp ⊢; omega) hrest
    exact ⟨n₁ + 1, n₂, by omega, by rw [repeatPair_succ, ih1], ih2⟩

theorem gapPairs_split_pair {a : Fin 2} {w : List Bool} {mult : List ℕ}
    (hm : mult.length = (spotsOfWord a w).length) {k : ℕ} {G₁ : List Bool} {x y : Bool}
    {G₂ : List Bool} (hG : G₁.length % 2 = 0)
    (heq : gapPairs a w mult k = G₁ ++ [x, y] ++ G₂) :
    ∃ (b : Bool) (idx : ℕ) (hidx : idx < mult.length),
      (spotsOfWord a w)[idx]'(hm ▸ hidx) = (k, b) ∧ 0 < mult[idx] ∧
      (x, y) = (if b then (false, true) else (true, false)) ∧
      G₁ ++ G₂ = gapPairs a w (mult.set idx (mult[idx] - 1)) k := by
  have find_idx : ∀ b : Bool, 0 < multAtSpot a w mult (k, b) →
      ∃ idx : ℕ, ∃ hidx : idx < mult.length,
        (spotsOfWord a w)[idx]'(hm ▸ hidx) = (k, b) ∧ mult[idx] = multAtSpot a w mult (k, b) := by
    intro b hpos
    have hmem : (k, b) ∈ spotsOfWord a w := by
      by_contra hnot; have := multAtSpot_eq_zero_of_not_mem (mult := mult) hnot; omega
    obtain ⟨idx, his, hget⟩ := List.getElem_of_mem hmem
    exact ⟨idx, hm.symm ▸ his, hget, (multAtSpot_getElem hm his).symm.trans (by rw [hget])⟩
  have hnodup := spotsOfWord_nodup a w
  have set_c : ∀ {idx : ℕ} (hidx : idx < mult.length),
      (spotsOfWord a w)[idx]'(hm ▸ hidx) = (k, false) →
      multAtSpot a w (mult.set idx (mult[idx] - 1)) (k, false) = mult[idx] - 1 ∧
        multAtSpot a w (mult.set idx (mult[idx] - 1)) (k, true) =
          multAtSpot a w mult (k, true) := by
    intro idx hidx hsp
    have his : idx < (spotsOfWord a w).length := hm ▸ hidx
    rw [multAtSpot_set his hm, multAtSpot_set his hm, hsp]; simp
  have set_d : ∀ {idx : ℕ} (hidx : idx < mult.length),
      (spotsOfWord a w)[idx]'(hm ▸ hidx) = (k, true) →
      multAtSpot a w (mult.set idx (mult[idx] - 1)) (k, false) =
          multAtSpot a w mult (k, false) ∧
        multAtSpot a w (mult.set idx (mult[idx] - 1)) (k, true) = mult[idx] - 1 := by
    intro idx hidx hsp
    have his : idx < (spotsOfWord a w).length := hm ▸ hidx
    rw [multAtSpot_set his hm, multAtSpot_set his hm, hsp]; simp
  rw [gapPairs_def] at heq; dsimp only at heq
  split_ifs at heq with hb1
  · rcases even_split_pair (by simp) hG heq with
        ⟨L'', h1, rfl, _⟩ | ⟨R', rfl, h2, hR'm⟩
    · obtain ⟨hc, hxy, hsum⟩ := repeatPair_split_pair hG h1
      obtain ⟨idx, hidx, hsp, hmult⟩ := find_idx false hc
      obtain ⟨hc', hd'⟩ := set_c hidx hsp
      refine ⟨false, idx, hidx, hsp, hmult ▸ hc, hxy, ?_⟩
      rw [gapPairs_def, ite_eq_left hb1, hc', hd', hmult, ← List.append_assoc, hsum]
    · obtain ⟨hd, hxy, hsum⟩ := repeatPair_split_pair hR'm h2
      obtain ⟨idx, hidx, hsp, hmult⟩ := find_idx true hd
      obtain ⟨hc', hd'⟩ := set_d hidx hsp
      refine ⟨true, idx, hidx, hsp, hmult ▸ hd, hxy, ?_⟩
      rw [gapPairs_def, ite_eq_left hb1, hc', hd', hmult, List.append_assoc, hsum]
  · rcases even_split_pair (by simp) hG heq with
        ⟨L'', h1, rfl, _⟩ | ⟨R', rfl, h2, hR'm⟩
    · obtain ⟨hd, hxy, hsum⟩ := repeatPair_split_pair hG h1
      obtain ⟨idx, hidx, hsp, hmult⟩ := find_idx true hd
      obtain ⟨hc', hd'⟩ := set_d hidx hsp
      refine ⟨true, idx, hidx, hsp, hmult ▸ hd, hxy, ?_⟩
      rw [gapPairs_def, ite_eq_right hb1, hc', hd', hmult, ← List.append_assoc, hsum]
    · obtain ⟨hc, hxy, hsum⟩ := repeatPair_split_pair hR'm h2
      obtain ⟨idx, hidx, hsp, hmult⟩ := find_idx false hc
      obtain ⟨hc', hd'⟩ := set_c hidx hsp
      refine ⟨false, idx, hidx, hsp, hmult ▸ hc, hxy, ?_⟩
      rw [gapPairs_def, ite_eq_right hb1, hc', hd', hmult, List.append_assoc, hsum]

private lemma insertAbove_set_eq_of_ne {a : Fin 2} {w : List Bool} {mult : List ℕ}
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length)
    (hm : mult.length = (spotsOfWord a w).length) (val k j : ℕ)
    (hk : k = (spotsOfWord a w)[idx].1) :
    insertAbove a w (mult.set idx val) k j = insertAbove a w mult k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [insertAbove_succ, insertAbove_succ]; split_ifs
    · rfl
    · have h1 : (j + 1, false) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hk; omega
      have h2 : (j + 1, true) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hk; omega
      simp [gapPairs_def, multAtSpot_set hidx hm, h1, h2, ih]

private lemma insertDownTo_set_eq_of_lt {a : Fin 2} {w : List Bool} {mult : List ℕ}
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length)
    (hm : mult.length = (spotsOfWord a w).length) (val j : ℕ)
    (hj : j < (spotsOfWord a w)[idx].1) :
    insertDownTo a w (mult.set idx val) j = insertDownTo a w mult j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (j + 1, false) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hj; omega
    have h2 : (j + 1, true) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hj; omega
    simp [insertDownTo_succ, gapPairs_def, multAtSpot_set hidx hm, h1, h2, ih (by omega)]

theorem insertSpots_set_gap {a : Fin 2} {w₀ : List Bool} {mult : List ℕ}
    (hm : mult.length = (spotsOfWord a w₀).length) {idx : ℕ} (hidx : idx < mult.length)
    {k_g : ℕ} {b : Bool} (hsp : (spotsOfWord a w₀)[idx]'(hm ▸ hidx) = (k_g, b))
    (hk1 : 1 ≤ k_g) (_hk2 : k_g ≤ w₀.length / 2 + 1) (val : ℕ) :
    (k_g = w₀.length / 2 + 1 →
      insertSpots a w₀ (mult.set idx val) =
        l0Prefix a w₀ ++ gapPairs a w₀ (mult.set idx val) (w₀.length / 2 + 1) ++
          insertDownTo a w₀ mult (w₀.length / 2)) ∧
    (k_g ≤ w₀.length / 2 →
      insertSpots a w₀ (mult.set idx val) =
        prefBelow a w₀ mult k_g ++
          [bitAt a w₀ (2 * k_g), bitAt a w₀ (2 * k_g - 1)] ++
          gapPairs a w₀ (mult.set idx val) k_g ++ insertDownTo a w₀ mult (k_g - 1)) := by
  have his : idx < (spotsOfWord a w₀).length := hm ▸ hidx
  have hsp1 : (spotsOfWord a w₀)[idx].1 = k_g := congrArg Prod.fst hsp
  refine ⟨fun htop ↦ ?_, fun hle ↦ ?_⟩
  · rw [insertSpots_def, ← l0Prefix_def]
    congr 1; exact insertDownTo_set_eq_of_lt his hm val _ (by omega)
  · rw [insertSpots_split a w₀ (mult.set idx val) hle]
    have hpref : prefBelow a w₀ (mult.set idx val) k_g = prefBelow a w₀ mult k_g := by
      rw [prefBelow_def, prefBelow_def]
      have h1 : (w₀.length / 2 + 1, false) ≠ (spotsOfWord a w₀)[idx] := by
        rw [hsp]; intro h; simp at h; omega
      have h2 : (w₀.length / 2 + 1, true) ≠ (spotsOfWord a w₀)[idx] := by
        rw [hsp]; intro h; simp at h; omega
      have hgap : gapPairs a w₀ (mult.set idx val) (w₀.length / 2 + 1) =
          gapPairs a w₀ mult (w₀.length / 2 + 1) := by
        simp [gapPairs_def, multAtSpot_set his hm, h1, h2]
      rw [hgap, insertAbove_set_eq_of_ne his hm val k_g _ hsp1.symm]
    have hdown : insertDownTo a w₀ (mult.set idx val) k_g =
        [bitAt a w₀ (2 * k_g), bitAt a w₀ (2 * k_g - 1)] ++
          gapPairs a w₀ (mult.set idx val) k_g ++ insertDownTo a w₀ mult (k_g - 1) := by
      conv_lhs => rw [show k_g = (k_g - 1) + 1 by omega, insertDownTo_succ,
        Nat.sub_add_cancel hk1]
      rw [insertDownTo_set_eq_of_lt his hm val (k_g - 1) (by omega)]
    rw [hpref, hdown]; simp only [List.append_assoc]

theorem l0Prefix_length {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val) :
    (l0Prefix a w).length = a.val := by
  fin_cases a
  · simp [l0Prefix_def]
  · have hpos : 0 < w.length := by simp at hw; omega
    simp [l0Prefix_def, hpos]

private lemma head?_insertDownTo {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {j : ℕ} (hj : 1 ≤ j) : (insertDownTo a w mult j).head? = some (bitAt a w (2 * j)) := by
  cases j with | zero => omega | succ _ => simp

private lemma getLast?_gapPairs_of_pos_true_false {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {k : ℕ} (hb : bitAt a w (2 * k - 1) = false) (hd : multAtSpot a w mult (k, true) = 0)
    (hc : 0 < multAtSpot a w mult (k, false)) :
    (gapPairs a w mult k).getLast? = some false := by
  rw [gapPairs_def, ite_eq_left hb, hd, repeatPair_zero, List.append_nil]
  exact getLast?_repeatPair hc

private lemma getLast?_gapPairs_of_pos_false_true {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {k : ℕ} (hb : bitAt a w (2 * k - 1) = true) (hc : multAtSpot a w mult (k, false) = 0)
    (hd : 0 < multAtSpot a w mult (k, true)) :
    (gapPairs a w mult k).getLast? = some true := by
  rw [gapPairs_def, ite_eq_right (by rw [hb]; decide), hc, repeatPair_zero, List.append_nil]
  exact getLast?_repeatPair hd

private lemma prefBelow_tail_pair_or_singleton {a : Fin 2} {w₀ : List Bool}
    (mult : List ℕ) {j : ℕ} (hj : j + 1 ≤ w₀.length / 2) :
    ∃ p : List Bool, prefBelow a w₀ mult (j + 1) = p ++ gapPairs a w₀ mult (j + 2) ∧
      (j + 1 = w₀.length / 2 → p = l0Prefix a w₀) ∧
      (j + 1 < w₀.length / 2 →
        ∃ q, p = q ++ [bitAt a w₀ (2 * (j + 2)), bitAt a w₀ (2 * (j + 2) - 1)]) := by
  rcases eq_or_lt_of_le hj with htop | hlt
  · refine ⟨l0Prefix a w₀, ?_, fun _ ↦ rfl, fun h ↦ by omega⟩
    rw [prefBelow_def, htop, insertAbove_of_le _ _ _ le_rfl, List.append_nil, ← htop]
  · refine ⟨prefBelow a w₀ mult (j + 2) ++
        [bitAt a w₀ (2 * (j + 2)), bitAt a w₀ (2 * (j + 2) - 1)], ?_,
      fun h ↦ by omega, fun _ ↦ ⟨prefBelow a w₀ mult (j + 2), rfl⟩⟩
    rw [prefBelow_succ_step a w₀ mult hlt]

theorem not_isRemovableBlock_original_block {a : Fin 2} {w₀ : List Bool}
    (hc : IsCanonWord a w₀) (hz : ZeroZeroOneOneProp w₀) (mult : List ℕ)
    {j : ℕ} (hj : j + 1 ≤ w₀.length / 2) :
    let v := gapPairs a w₀ mult (j + 1) ++ insertDownTo a w₀ mult j
    ¬ isRemovableBlock a (prefBelow a w₀ mult (j + 1) ++
      [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)] ++ v) (v.length / 2 + 1) := by
  intro v hrem
  set W := prefBelow a w₀ mult (j + 1) ++
    [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)] ++ v
  have hv_mod : v.length % 2 = 0 := by
    have := insertDownTo_length_mod_two a w₀ mult j
    simp only [v, List.length_append, gapPairs_length]; omega
  have hP_mod : (prefBelow a w₀ mult (j + 1)).length % 2 = a.val := by
    have hW : W = insertSpots a w₀ mult := by
      rw [insertSpots_split a w₀ mult hj]
      conv_rhs => rw [insertDownTo_succ]
      simp only [W, v, List.append_assoc]
    have hWmod := insertSpots_length_mod_two ((isCanonWord_iff a w₀).mp hc).1 mult
    rw [← hW] at hWmod; simp only [W, List.length_append, List.length_cons,
      List.length_nil] at hWmod; omega
  have hsp := isRemovableBlock_splice_iff (a := a) hv_mod hP_mod
    (x := bitAt a w₀ (2 * (j + 1))) (y := bitAt a w₀ (2 * (j + 1) - 1))
    (u := prefBelow a w₀ mult (j + 1))
  have hW_eq : prefBelow a w₀ mult (j + 1) ++
      [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)] ++ v = W := rfl
  rw [hW_eq] at hsp
  have hmod₀ := ((isCanonWord_iff a w₀).mp hc).1
  have hlen₀ : w₀.length = 2 * (w₀.length / 2) + a.val := by have := a.isLt; omega
  have hk1_eq : 2 * (v.length / 2 + 1) + 1 = v.length + 3 := by omega
  have hk0_eq : 2 * (v.length / 2 + 1) - 2 = v.length := by omega
  have hWlen : W.length = (prefBelow a w₀ mult (j + 1)).length + 2 + v.length := by
    dsimp only [W]; simp only [List.length_append, List.length_cons, List.length_nil]
  obtain ⟨p, hpeq, hptop, hplt⟩ := prefBelow_tail_pair_or_singleton (a := a) mult hj
  have hbit_left : ∀ b, bitAt a w₀ (2 * (j + 2) - 1) = b →
      (multAtSpot a w₀ mult (j + 2, !b) = 0 → bitAt a W (v.length + 3) = b) ∧
      (0 < multAtSpot a w₀ mult (j + 2, !b) →
        blockAt a W (v.length / 2 + 2) = if b then (true, false) else (false, true)) := by
    intro b hb_eq
    have hP_nonnil_or : b = true ∨ prefBelow a w₀ mult (j + 1) ≠ [] := by
      by_cases htop : j + 1 = w₀.length / 2
      · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
        · left
          rw [show 2 * (j + 2) - 1 = 2 * (w₀.length / 2) + 1 by omega,
            bitAt_of_gt 0 w₀ (by omega), groundBit_pos 0 (by omega)] at hb_eq
          simpa using hb_eq.symm
        · right; rw [hpeq, hptop htop]; simp [l0Prefix_def, show 0 < w₀.length by omega]
      · right; obtain ⟨q, hqp⟩ := hplt (by omega); rw [hpeq, hqp]; simp
    refine ⟨fun hzero ↦ ?_, fun hpos ↦ ?_⟩
    · have hp_last : ∀ b', b' = b →
          (gapPairs a w₀ mult (j + 2)).getLast? = some b' ∨
            gapPairs a w₀ mult (j + 2) = [] := by
        intro b' hb'
        cases b
        · have hzero' : multAtSpot a w₀ mult (j + 2, true) = 0 := hzero
          rw [gapPairs_def, ite_eq_left hb_eq, hzero', repeatPair_zero, List.append_nil]
          cases hc_pos : multAtSpot a w₀ mult (j + 2, false) with
          | zero => right; simp
          | succ c => left; rw [← hb']; exact getLast?_repeatPair (Nat.succ_pos c)
        · have hzero' : multAtSpot a w₀ mult (j + 2, false) = 0 := hzero
          rw [gapPairs_def, ite_eq_right (by rw [hb_eq]; decide), hzero', repeatPair_zero,
            List.append_nil]
          cases hd_pos : multAtSpot a w₀ mult (j + 2, true) with
          | zero => right; simp
          | succ d => left; rw [← hb']; exact getLast?_repeatPair (Nat.succ_pos d)
      rcases hp_last b rfl with hgl | hnil
      · have hPgl : (prefBelow a w₀ mult (j + 1)).getLast? = some b := by
          rw [hpeq, getLast?_append_eq_of_ne_nil (by intro h; rw [h] at hgl; simp at hgl), hgl]
        cases hrev : (prefBelow a w₀ mult (j + 1)).reverse with
        | nil => simp [List.getLast?_eq_head?_reverse, hrev] at hPgl
        | cons x xs =>
          have hP' : prefBelow a w₀ mult (j + 1) = xs.reverse ++ [x] := by
            simpa using congrArg List.reverse hrev
          have hx : x = b := by
            rw [hP', List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
              Option.some.injEq] at hPgl
            exact hPgl
          have hPlen : 1 ≤ (prefBelow a w₀ mult (j + 1)).length := by rw [hP']; simp
          rw [bitAt_eq_getElem! a W (by omega) (by omega),
            show W.length - (v.length + 3) = xs.reverse.length by
              rw [hWlen, hP']; simp only [List.length_append, List.length_singleton]; omega]
          dsimp only [W]
          rw [List.append_assoc, hP', List.append_assoc xs.reverse [x],
            getElem!_append_right' le_rfl, Nat.sub_self]; exact hx
      · rcases hP_nonnil_or with rfl | hne
        · by_cases hPnil : prefBelow a w₀ mult (j + 1) = []
          · have hP0 : (prefBelow a w₀ mult (j + 1)).length = 0 := by rw [hPnil]; simp
            have ha0 : a = 0 := Fin.ext (by have := hP_mod; rw [hP0] at this; omega)
            subst ha0; rw [bitAt_of_gt 0 W (by rw [hWlen, hP0]; omega), groundBit_pos 0 (by omega)]
            simp only [Fin.val_zero, add_zero, decide_eq_true_eq]; omega
          · have hPgl : (prefBelow a w₀ mult (j + 1)).getLast? = some true := by
              rw [hpeq, hnil, List.append_nil]
              by_cases htop : j + 1 = w₀.length / 2
              · rw [hptop htop]
                obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
                · rw [hpeq, hptop htop, hnil, List.append_nil, l0Prefix_def] at hPnil; simp at hPnil
                · have hpos0 : 0 < w₀.length := by omega
                  have hw0 : w₀[0]! = true := by
                    rw [← Nat.sub_self w₀.length, ← bitAt_eq_getElem! 1 w₀ (by omega) le_rfl,
                      show w₀.length = 2 * (j + 2) - 1 by omega]
                    exact hb_eq
                  rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩, hw0]; rfl
              · obtain ⟨q, hqp⟩ := hplt (by omega)
                rw [hqp, getLast?_append_eq_of_ne_nil (by simp)]; simp [hb_eq]
            rcases hrev : (prefBelow a w₀ mult (j + 1)).reverse with _ | ⟨x, xs⟩
            · simp [List.getLast?_eq_head?_reverse, hrev] at hPgl
            · have hP' : prefBelow a w₀ mult (j + 1) = xs.reverse ++ [x] := by
                simpa using congrArg List.reverse hrev
              have hx : x = true := by
                rw [hP', List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
                  Option.some.injEq] at hPgl; exact hPgl
              rw [bitAt_eq_getElem! a W (by omega) (by rw [hWlen, hP']; simp; omega),
                show W.length - (v.length + 3) = xs.reverse.length by
                  rw [hWlen, hP']; simp only [List.length_append, List.length_singleton]; omega]
              dsimp only [W]
              rw [List.append_assoc, hP', List.append_assoc xs.reverse [x],
                getElem!_append_right' le_rfl, Nat.sub_self]; exact hx
        · have hPgl : (prefBelow a w₀ mult (j + 1)).getLast? = some b := by
            rw [hpeq, hnil, List.append_nil]
            by_cases htop : j + 1 = w₀.length / 2
            · rw [hptop htop]
              obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
              · rw [hpeq, hptop htop, hnil, List.append_nil, l0Prefix_def] at hne; simp at hne
              · have hpos0 : 0 < w₀.length := by omega
                have hw0 : w₀[0]! = b := by
                  rw [← Nat.sub_self w₀.length, ← bitAt_eq_getElem! 1 w₀ (by omega) le_rfl,
                    show w₀.length = 2 * (j + 2) - 1 by omega]
                  exact hb_eq
                rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩, hw0]; rfl
            · obtain ⟨q, hqp⟩ := hplt (by omega)
              rw [hqp, getLast?_append_eq_of_ne_nil (by simp)]; simp [hb_eq]
          rcases hrev : (prefBelow a w₀ mult (j + 1)).reverse with _ | ⟨x, xs⟩
          · simp [List.getLast?_eq_head?_reverse, hrev] at hPgl
          · have hP' : prefBelow a w₀ mult (j + 1) = xs.reverse ++ [x] := by
              simpa using congrArg List.reverse hrev
            have hx : x = b := by
              rw [hP', List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
                Option.some.injEq] at hPgl; exact hPgl
            rw [bitAt_eq_getElem! a W (by omega) (by rw [hWlen, hP']; simp; omega),
              show W.length - (v.length + 3) = xs.reverse.length by
                rw [hWlen, hP']; simp only [List.length_append, List.length_singleton]; omega]
            dsimp only [W]
            rw [List.append_assoc, hP', List.append_assoc xs.reverse [x],
              getElem!_append_right' le_rfl, Nat.sub_self]; exact hx
    · have hgap_len : 2 ≤ (gapPairs a w₀ mult (j + 2)).length := by
        rw [gapPairs_length]; cases b <;> simp at hpos ⊢ <;> omega
      have hPlen : 2 ≤ (prefBelow a w₀ mult (j + 1)).length := by
        rw [hpeq, List.length_append]; omega
      cases b
      · have hg : gapPairs a w₀ mult (j + 2) =
            repeatPair true false (multAtSpot a w₀ mult (j + 2, false)) ++
              repeatPair false true (multAtSpot a w₀ mult (j + 2, true)) := by
          rw [gapPairs_def, ite_eq_left hb_eq]
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hpos.ne')
        rw [hg, hn', repeatPair_succ_right] at hpeq
        obtain ⟨P', hP'⟩ : ∃ P', prefBelow a w₀ mult (j + 1) = P' ++ [false, true] :=
          ⟨p ++ repeatPair true false (multAtSpot a w₀ mult (j + 2, false)) ++
            repeatPair false true n', by rw [hpeq]; simp only [List.append_assoc]⟩
        have hWlen' : W.length = P'.length + 4 + v.length := by
          rw [hWlen, hP']; simp only [List.length_append, List.length_cons, List.length_nil]
        rw [blockAt_def, show 2 * (v.length / 2 + 2) = v.length + 4 by omega,
          show v.length + 4 - 1 = v.length + 3 by omega,
          bitAt_eq_getElem! a W (by omega) (by omega),
          bitAt_eq_getElem! a W (by omega) (by omega),
          show W.length - (v.length + 4) = P'.length by omega,
          show W.length - (v.length + 3) = P'.length + 1 by omega]
        dsimp only [W]
        rw [hP', List.append_assoc P' [false, true], List.append_assoc _ _ v,
          getElem!_append_right' le_rfl, getElem!_append_right' (Nat.le_succ _), Nat.sub_self,
          show P'.length + 1 - P'.length = 1 by omega]; rfl
      · have hg : gapPairs a w₀ mult (j + 2) =
            repeatPair false true (multAtSpot a w₀ mult (j + 2, true)) ++
              repeatPair true false (multAtSpot a w₀ mult (j + 2, false)) := by
          rw [gapPairs_def, ite_eq_right (by rw [hb_eq]; decide)]
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hpos.ne')
        rw [hg, hn', repeatPair_succ_right] at hpeq
        obtain ⟨P', hP'⟩ : ∃ P', prefBelow a w₀ mult (j + 1) = P' ++ [true, false] :=
          ⟨p ++ repeatPair false true (multAtSpot a w₀ mult (j + 2, true)) ++
            repeatPair true false n', by rw [hpeq]; simp only [List.append_assoc]⟩
        have hWlen' : W.length = P'.length + 4 + v.length := by
          rw [hWlen, hP']; simp only [List.length_append, List.length_cons, List.length_nil]
        rw [blockAt_def, show 2 * (v.length / 2 + 2) = v.length + 4 by omega,
          show v.length + 4 - 1 = v.length + 3 by omega,
          bitAt_eq_getElem! a W (by omega) (by omega),
          bitAt_eq_getElem! a W (by omega) (by omega),
          show W.length - (v.length + 4) = P'.length by omega,
          show W.length - (v.length + 3) = P'.length + 1 by omega]
        dsimp only [W]
        rw [hP', List.append_assoc P' [true, false], List.append_assoc _ _ v,
          getElem!_append_right' le_rfl, getElem!_append_right' (Nat.le_succ _), Nat.sub_self,
          show P'.length + 1 - P'.length = 1 by omega]; rfl
  rcases hrem with hr01 | hr10
  · obtain ⟨hxy, hdet, hcond⟩ := hsp.1.mp hr01
    have hblk : blockAt a w₀ (j + 1) = (false, true) := by rw [blockAt_def]; exact hxy
    have hnoR := (noRemovable_iff_zeroZeroOneOneProp hc).mpr hz
    have hnot_det : ¬ isIndeterminateBlock01 a w₀ (j + 1) := fun hi ↦
      let ⟨k₀, hr⟩ := exists_removable_of_exists_indeterminate hc ⟨_, Or.inl hi⟩
      hnoR k₀ hr
    have hp1 : bitAt a w₀ (2 * (j + 1) + 1) = false := by
      by_contra hb
      have hbt : bitAt a w₀ (2 * (j + 1) + 1) = true := Bool.eq_true_of_not_eq_false hb
      have hdet01 : isDeterminateBlock01 a w₀ (j + 1) :=
        ⟨by omega, hj, hblk, fun h ↦ hnot_det ⟨by omega, hj, hblk, h⟩⟩
      exact hnoR (j + 1) (Or.inl ⟨hdet01, Or.inl hbt⟩)
    have hp2 : bitAt a w₀ (2 * (j + 1) - 2) = true := by
      by_contra hb
      have hbf : bitAt a w₀ (2 * (j + 1) - 2) = false := Bool.eq_false_iff.mpr hb
      have hdet01 : isDeterminateBlock01 a w₀ (j + 1) :=
        ⟨by omega, hj, hblk, fun h ↦ hnot_det ⟨by omega, hj, hblk, h⟩⟩
      exact hnoR (j + 1) (Or.inl ⟨hdet01, Or.inr hbf⟩)
    have hj2 : 2 ≤ j + 1 := by
      by_contra hlt; obtain rfl : j = 0 := (by omega)
      simp at hp2
    have hprev : bitAt a W (v.length + 3) = false := by
      rcases Nat.eq_zero_or_pos (multAtSpot a w₀ mult (j + 2, true)) with hd0 | hdpos
      · exact (hbit_left false (by simpa [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega]
          using hp1)).1 hd0
      · exact absurd ((hbit_left false (by simpa [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega]
          using hp1)).2 hdpos) hdet
    have hnext : bitAt a W v.length = true := by
      have hd0 : multAtSpot a w₀ mult (j + 1, true) = 0 := multAtSpot_eq_zero_of_not_mem fun hm ↦
        ((isBlockSpot01_def a w₀ (j + 1)).mp
          (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)).2.1 hblk
      have hy_t : bitAt a w₀ (2 * (j + 1) - 1) = true := (Prod.mk.inj hxy).2
      have hvh : v.head? = some true := by
        dsimp only [v]
        rw [gapPairs_def, ite_eq_right (by rw [hy_t]; decide), hd0, repeatPair_zero,
          List.nil_append]
        cases hc_pos : multAtSpot a w₀ mult (j + 1, false) with
        | succ _ => simp
        | zero =>
          rw [repeatPair_zero, List.nil_append, head?_insertDownTo _ (by omega),
            show 2 * j = 2 * (j + 1) - 2 by omega, hp2]
      rcases hv_eq : v with _ | ⟨v₀, vs⟩
      · rw [hv_eq] at hvh; simp at hvh
      · have hvh' : v₀ = true := by rw [hv_eq] at hvh; simpa using hvh
        have hWlen' : W.length = (prefBelow a w₀ mult (j + 1)).length + 2 + (v₀ :: vs).length := by
          rw [← hv_eq]; exact hWlen
        rw [bitAt_eq_getElem! a W (by simp) (by omega),
          show W.length - (v₀ :: vs).length = (prefBelow a w₀ mult (j + 1)).length + 2 by omega]
        dsimp only [W]
        rw [hv_eq, getElem!_append_right' (by simp),
          show (prefBelow a w₀ mult (j + 1)).length + 2 -
            ((prefBelow a w₀ mult (j + 1) ++
              [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)]).length) = 0 by simp]
        exact hvh'
    rw [hk1_eq, hprev, hk0_eq, hnext] at hcond; rcases hcond with h | h <;> simp at h
  · obtain ⟨hxy, hdet, hcond⟩ := hsp.2.mp hr10
    have hblk : blockAt a w₀ (j + 1) = (true, false) := by rw [blockAt_def]; exact hxy
    have hno := no_removable_no_indeterminate_of_zeroZeroOneOneProp hmod₀ hz
    have hnot_det : ¬ isIndeterminateBlock10 a w₀ (j + 1) := fun hi ↦ hno.2 _ (Or.inr hi)
    have hdet10 : isDeterminateBlock10 a w₀ (j + 1) :=
      ⟨by omega, hj, hblk, fun h ↦ hnot_det ⟨by omega, hj, hblk, h⟩⟩
    have hp1 : bitAt a w₀ (2 * (j + 1) + 1) = true := by
      by_contra hb
      exact hno.1 (j + 1) (Or.inr ⟨hdet10, Or.inl (Bool.eq_false_iff.mpr hb)⟩)
    have hp2 : bitAt a w₀ (2 * (j + 1) - 2) = false := by
      by_contra hb
      exact hno.1 (j + 1) (Or.inr ⟨hdet10, Or.inr (Bool.eq_true_of_not_eq_false hb)⟩)
    have hprev : bitAt a W (v.length + 3) = true := by
      rcases Nat.eq_zero_or_pos (multAtSpot a w₀ mult (j + 2, false)) with hc0 | hcpos
      · exact (hbit_left true (by simpa [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega]
          using hp1)).1 hc0
      · exact absurd ((hbit_left true (by simpa [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega]
          using hp1)).2 hcpos) hdet
    have hnext : bitAt a W v.length = false := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have hc0 : multAtSpot a w₀ mult (1, false) = 0 := multAtSpot_eq_zero_of_not_mem fun hm ↦
          ((isBlockSpot10_def a w₀ 1).mp
            (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)).2.1 hblk
        have hy_f : bitAt a w₀ (2 * (0 + 1) - 1) = false := (Prod.mk.inj hxy).2
        have hv_eq : v = repeatPair false true (multAtSpot a w₀ mult (1, true)) := by
          dsimp only [v]; rw [gapPairs_def, ite_eq_left hy_f, hc0]; simp
        cases hd_pos : multAtSpot a w₀ mult (1, true) with
        | zero =>
          have hv0 : v = [] := by rw [hv_eq, hd_pos, repeatPair_zero]
          rw [hv0]; simp
        | succ d' =>
          have hv_cons : v = false :: (true :: repeatPair false true d') := by
            rw [hv_eq, hd_pos, repeatPair_succ]
          have hWlen' : W.length =
              (prefBelow a w₀ mult (0 + 1)).length + 2 +
                (false :: true :: repeatPair false true d').length := by
            rw [← hv_cons]; exact hWlen
          rw [bitAt_eq_getElem! a W (by rw [hv_cons]; simp) (by omega),
            show W.length - v.length = (prefBelow a w₀ mult (0 + 1)).length + 2 by
              rw [hWlen]; omega]
          dsimp only [W]
          rw [getElem!_append_right' (by simp),
            show (prefBelow a w₀ mult (0 + 1)).length + 2 -
              ((prefBelow a w₀ mult (0 + 1) ++
                [bitAt a w₀ (2 * (0 + 1)), bitAt a w₀ (2 * (0 + 1) - 1)]).length) = 0 by simp,
            hv_cons]; rfl
      · have hc0 : multAtSpot a w₀ mult (j + 1, false) = 0 :=
          multAtSpot_eq_zero_of_not_mem fun hm ↦
            ((isBlockSpot10_def a w₀ (j + 1)).mp
              (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)).2.1 hblk
        have hy_f : bitAt a w₀ (2 * (j + 1) - 1) = false := (Prod.mk.inj hxy).2
        have hvh : v.head? = some false := by
          dsimp only [v]
          rw [gapPairs_def, ite_eq_left hy_f, hc0, repeatPair_zero, List.nil_append]
          cases hd_pos : multAtSpot a w₀ mult (j + 1, true) with
          | succ _ => simp
          | zero =>
            rw [repeatPair_zero, List.nil_append, head?_insertDownTo _ hjpos,
              show 2 * j = 2 * (j + 1) - 2 by omega, hp2]
        rcases hv_eq : v with _ | ⟨v₀, vs⟩
        · rw [hv_eq] at hvh; simp at hvh
        · have hvh' : v₀ = false := by rw [hv_eq] at hvh; simpa using hvh
          have hWlen' : W.length =
              (prefBelow a w₀ mult (j + 1)).length + 2 + (v₀ :: vs).length := by
            rw [← hv_eq]; exact hWlen
          rw [bitAt_eq_getElem! a W (by simp) (by omega),
            show W.length - (v₀ :: vs).length = (prefBelow a w₀ mult (j + 1)).length + 2 by omega]
          dsimp only [W]
          rw [hv_eq, getElem!_append_right' (by simp),
            show (prefBelow a w₀ mult (j + 1)).length + 2 -
              ((prefBelow a w₀ mult (j + 1) ++
                [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)]).length) = 0 by simp]
          exact hvh'
    rw [hk1_eq, hprev, hk0_eq, hnext] at hcond; rcases hcond with h | h <;> simp at h

/-- Removing a removable block from `insertSpots a w₀ mult` removes a single block from one spot
of `mult`, decrementing its multiplicity by `1`. -/
theorem removeBlockAt_insertSpots {a : Fin 2} {w₀ : List Bool}
    (hc : IsCanonWord a w₀) (hz : ZeroZeroOneOneProp w₀)
    {mult : List ℕ} (hm : mult.length = (spotsOfWord a w₀).length)
    {k : ℕ} (hrem : isRemovableBlock a (insertSpots a w₀ mult) k) :
    ∃ (idx : ℕ) (hidx : idx < mult.length),
      0 < mult[idx] ∧
      removeBlockAt (insertSpots a w₀ mult) k =
        insertSpots a w₀ (mult.set idx (mult[idx] - 1)) := by
  have hk1 : 1 ≤ k := by rcases hrem with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  have hkm : k ≤ (insertSpots a w₀ mult).length / 2 := by
    rcases hrem with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩ <;> exact h
  set W := insertSpots a w₀ mult
  have hWdef : W = insertSpots a w₀ mult := rfl
  obtain ⟨hsp, hrem_eq, hvlen⟩ := removeBlockAt_splice (a := a) hk1 hkm
  set u := W.take (W.length - 2 * k); set v := W.drop (W.length - 2 * (k - 1))
  set x := bitAt a W (2 * k); set y := bitAt a W (2 * k - 1)
  have hWmod : W.length % 2 = a.val :=
    insertSpots_length_mod_two ((isCanonWord_iff a w₀).mp hc).1 mult
  have hv_mod : v.length % 2 = 0 := by omega
  have hu_mod : u.length % 2 = a.val := by
    have hlen := congrArg List.length hsp
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  have hw₀_mod := ((isCanonWord_iff a w₀).mp hc).1
  have hL0len : (l0Prefix a w₀).length = a.val := l0Prefix_length hw₀_mod
  obtain ⟨u', hu_eq, hu'_mod⟩ : ∃ u', u = l0Prefix a w₀ ++ u' ∧ u'.length % 2 = 0 := by
    fin_cases a
    · exact ⟨u, by simp [l0Prefix_def], hu_mod⟩
    · have hpos0 : 0 < w₀.length := by simp at hw₀_mod; omega
      rcases u with _ | ⟨u₀, u'⟩
      · simp at hu_mod
      · have hhead : u₀ = w₀[0]! := by
          have h1 := congrArg List.head?
            (hsp.symm.trans (by rw [hWdef, insertSpots_def, ← l0Prefix_def]))
          rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩] at h1
          simpa using h1
        refine ⟨u', ?_, by simp at hu_mod ⊢; omega⟩
        rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩, hhead]; rfl
  have heq_tail : gapPairs a w₀ mult (w₀.length / 2 + 1) ++ insertDownTo a w₀ mult (w₀.length / 2) =
      u' ++ [x, y] ++ v := by
    have h1 := hsp.symm.trans (by rw [hWdef, insertSpots_def, ← l0Prefix_def])
    rw [hu_eq, List.append_assoc, List.append_assoc, List.append_assoc (l0Prefix a w₀)] at h1
    simpa [List.append_assoc] using (List.append_cancel_left h1).symm
  have aux : ∀ (j : ℕ) (hj : j ≤ w₀.length / 2) (R' : List Bool), R'.length % 2 = 0 →
      insertDownTo a w₀ mult j = R' ++ [x, y] ++ v →
      u = prefBelow a w₀ mult j ++ R' →
      ∃ (idx : ℕ) (hidx : idx < mult.length), 0 < mult[idx] ∧
        u ++ v = insertSpots a w₀ (mult.set idx (mult[idx] - 1)) := by
    intro j; induction j with
    | zero => intro _ R' _ h _; cases R' <;> simp at h
    | succ j ih =>
      intro hj R' hR'm hdown hu_pref
      rw [insertDownTo_succ, List.append_assoc] at hdown
      rcases R' with _ | ⟨r₀, _ | ⟨r₁, R''⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hdown
        rcases hdown with ⟨hx', hy', hv'⟩
        have hW' : W = prefBelow a w₀ mult (j + 1) ++
            [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)] ++
            (gapPairs a w₀ mult (j + 1) ++ insertDownTo a w₀ mult j) := by
          rw [hsp, hu_pref, ← hx', ← hy', ← hv']
          simp only [List.nil_append, List.append_assoc]
        have hk_eq : k =
            (gapPairs a w₀ mult (j + 1) ++ insertDownTo a w₀ mult j).length / 2 + 1 := by
          rw [hv']; omega
        exact absurd (hk_eq ▸ hW' ▸ hrem) (not_isRemovableBlock_original_block hc hz mult hj)
      · simp at hR'm
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hdown
        rcases hdown with ⟨hr0, hr1, hdown'⟩
        have hR''m : R''.length % 2 = 0 := by simp at hR'm ⊢; omega
        rcases even_split_pair (by simp) hR''m hdown' with
            ⟨L'', hgap_sp, hv_eq, _⟩ | ⟨R₂, hR''_eq, hrec, hR₂m⟩
        · obtain ⟨b, idx, hidx, hsp_idx, hpos, _, hgap_rep⟩ :=
            gapPairs_split_pair hm hR''m hgap_sp
          have hset := (insertSpots_set_gap hm hidx hsp_idx (by omega)
            (hj.trans (Nat.le_succ _)) (mult[idx] - 1)).2 hj
          refine ⟨idx, hidx, hpos, ?_⟩
          rw [hset, hu_pref, ← hr0, ← hr1, hv_eq]
          simpa [List.append_assoc] using
            congrArg (fun l ↦ prefBelow a w₀ mult (j + 1) ++
              [bitAt a w₀ (2 * (j + 1)), bitAt a w₀ (2 * (j + 1) - 1)] ++ l ++
              insertDownTo a w₀ mult j) hgap_rep
        · refine ih (by omega) R₂ hR₂m hrec ?_
          rw [hu_pref, hR''_eq, prefBelow_succ_step a w₀ mult (k := j) (by omega),
            ← hr0, ← hr1]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hrem_eq]
  rcases even_split_pair (by simp) hu'_mod heq_tail with
      ⟨L'', hgap_sp, hv_eq, _⟩ | ⟨R', hu'_eq, hrec, hR'm⟩
  · obtain ⟨b, idx, hidx, hsp_idx, hpos, _, hgap_rep⟩ := gapPairs_split_pair hm hu'_mod hgap_sp
    have hset := (insertSpots_set_gap hm hidx hsp_idx (by omega) le_rfl (mult[idx] - 1)).1 rfl
    refine ⟨idx, hidx, hpos, ?_⟩
    rw [hset, hu_eq, hv_eq]
    simpa [List.append_assoc] using
      congrArg (fun l ↦ l0Prefix a w₀ ++ l ++ insertDownTo a w₀ mult (w₀.length / 2)) hgap_rep
  · refine aux (w₀.length / 2) le_rfl R' hR'm hrec ?_
    rw [hu_eq, hu'_eq, prefBelow_def, insertAbove_of_le _ _ _ le_rfl,
      List.append_nil, List.append_assoc]

end Papers.arxiv_2605_30806
