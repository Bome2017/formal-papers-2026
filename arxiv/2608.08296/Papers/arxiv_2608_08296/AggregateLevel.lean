module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.AggregateScatter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Aggregate Sparsification Full Bisection Level Step

This module composes the four passes of a single bisection level (`j → j + 1`) in
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L273–306):

1. `aggLevelBisectProg`: parallel edge-balanced bisection of all `2 ^ j` active parts.
2. `aggLevelClassifyProg`: 4-bucket classification & exclusive prefix sums.
3. `aggLevelCountsProg`: per-child active and newly-isolated counts and prefix offsets.
4. `aggLevelScatterProg`: parallel scatter into `nextActData` and `isoPool` + slot-table updates.
5. Persistent register updates (`actData`, `actOff`, `isoPoolEnd`, `P`).

## Main definitions

- `aggLevelStepProg`: complete CREW PRAM body of the level loop `j = 0, ..., t - 1`.

## Main results

- `exists_interval_of_prefixSum`: locates the unique bucket containing an index in a prefix-sum
  partition.
- `eval_aggLevelStepProg`: preserves `LevelPartitionInv`, `IsoPoolInv`, and persistent array
  freshness/disjointness from `j` to `j + 1`, decays total induced edges by `5/6`, and runs in
  `O(M_j + 2^j + 1)` work and `O(log n * log m + j + 1)` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Locates the unique bucket `c < K` containing an index `k < ∑_{i < K} g i`. -/
theorem exists_interval_of_prefixSum {g : ℕ → ℕ} {K k : ℕ}
    (hk : k < ∑ i ∈ Finset.range K, g i) :
    ∃ c < K, (∑ i ∈ Finset.range c, g i) ≤ k ∧ k < ∑ i ∈ Finset.range (c + 1), g i := by
  induction K with
  | zero => simp at hk
  | succ m ih =>
    rw [Finset.sum_range_succ] at hk
    by_cases hLt : k < ∑ i ∈ Finset.range m, g i
    · rcases ih hLt with ⟨c, hc, h1, h2⟩
      exact ⟨c, by omega, h1, h2⟩
    · exact ⟨m, by omega, by omega, by rw [Finset.sum_range_succ]; exact hk⟩

/-- Complete bisection level step (`j → j + 1`) executed inside `forLoop 5 (.reg 4)` of
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L273–306). -/
def aggLevelStepProg : PRAMProg :=
  .seq aggLevelBisectProg <|
  .seq aggLevelClassifyProg <|
  .seq aggLevelCountsProg <|
  .seq aggLevelScatterProg <|
  .seq (.copyArrReg 0 26) <|
  .seq (.copyArrReg 7 24) <|
  .seq (.setReg 3 (.add (.reg 3) (.reg 11))) <|
  .setReg 2 (.reg 9)

private theorem aggLevelStep_isoPoolInv {w n t j isoPoolEnd newIsoTotal : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {partOf : Fin n → Fin (2 ^ j)} {partOfBis : Fin n → Fin (2 * 2 ^ j)}
    {mem mem1 mem4 : Mem}
    {adjOff adjData leftDel rightDel sideArr actOff actData isoPool isoStart isoLen : ArrId}
    {f : ℕ → ℕ → ℕ → ℕ} {isoLenFn : ℕ → ℕ}
    (hjt : j < t)
    (hInv : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData (2 ^ j) partOf)
    (hIso : IsoPoolInv mem leftDel rightDel isoPool isoStart isoLen t j isoPoolEnd partOf)
    (hOrd1 : OrderedAdjInv G w mem1 adjOff adjData leftDel rightDel (2 * 2 ^ j) partOfBis)
    (hPartDivBis : ∀ v : Fin n, (partOfBis v).1 / 2 = (partOf v).1)
    (hIsoStay : ∀ v : Fin n, mem leftDel v.1 = mem rightDel v.1 →
      (partOfBis v).1 = 2 * (partOf v).1 ∧ mem1 leftDel v.1 = mem1 rightDel v.1)
    (hActSide : ∀ v : Fin n, mem leftDel v.1 < mem rightDel v.1 →
      mem1 sideArr v.1 = (partOfBis v).1 % 2 ∧
      (partOfBis v).1 = 2 * (partOf v).1 + mem1 sideArr v.1)
    (hM2 : ∀ k, mem4 leftDel k = mem1 leftDel k)
    (hM3 : ∀ k, mem4 rightDel k = mem1 rightDel k)
    (hfChar : ∀ idx < mem actOff (2 ^ j), ∀ ws wa : ℕ,
      f ws wa idx = 1 ↔
        mem1 sideArr (mem actData idx) = ws ∧
        (if mem1 leftDel (mem actData idx) < mem1 rightDel (mem actData idx)
          then 1 else 0) = wa)
    (hIsoLenDef : ∀ c < 2 * 2 ^ j, isoLenFn c =
      (∑ idx ∈ Finset.range (mem actOff (c / 2 + 1)), f (c % 2) 0 idx) -
      ∑ idx ∈ Finset.range (mem actOff (c / 2)), f (c % 2) 0 idx)
    (hNewIsoTotal : newIsoTotal = ∑ c ∈ Finset.range (2 * 2 ^ j), isoLenFn c)
    (hOldPoolEq : ∀ k < isoPoolEnd, mem4 isoPool k = mem isoPool k)
    (hIsoSc : ∀ p < 2 ^ j,
      let lo := mem actOff p
      let hi := mem actOff (p + 1)
      let o0 := isoPoolEnd + ∑ i ∈ Finset.range (2 * p), isoLenFn i
      let o1 := isoPoolEnd + ∑ i ∈ Finset.range (2 * p + 1), isoLenFn i
      let o2 := isoPoolEnd + ∑ i ∈ Finset.range (2 * p + 2), isoLenFn i
      (∀ idx, lo ≤ idx → idx < hi → f 0 0 idx = 1 →
        mem4 isoPool (o0 + ((∑ i ∈ Finset.range idx, f 0 0 i) -
          ∑ i ∈ Finset.range lo, f 0 0 i)) = mem actData idx) ∧
      (∀ idx, lo ≤ idx → idx < hi → f 1 0 idx = 1 →
        mem4 isoPool (o1 + ((∑ i ∈ Finset.range idx, f 1 0 i) -
          ∑ i ∈ Finset.range lo, f 1 0 i)) = mem actData idx) ∧
      (∀ k, o0 ≤ k → k < o1 →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f 0 0 idx = 1 ∧
          o0 + ((∑ i ∈ Finset.range idx, f 0 0 i) -
            ∑ i ∈ Finset.range lo, f 0 0 i) = k ∧
          mem4 isoPool k = mem actData idx) ∧
      (∀ k, o1 ≤ k → k < o2 →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f 1 0 idx = 1 ∧
          o1 + ((∑ i ∈ Finset.range idx, f 1 0 i) -
            ∑ i ∈ Finset.range lo, f 1 0 i) = k ∧
          mem4 isoPool k = mem actData idx))
    (hSlots : ∀ c < 2 * 2 ^ j,
      let slot := c * 2 ^ (t - (j + 1)) * (t + 1) + (j + 1)
      mem4 isoStart slot = isoPoolEnd + ∑ i ∈ Finset.range c, isoLenFn i ∧
      mem4 isoLen slot = isoLenFn c)
    (hOtherSlots : ∀ idx, (∀ c < 2 * 2 ^ j,
        idx ≠ c * 2 ^ (t - (j + 1)) * (t + 1) + (j + 1)) →
      mem4 isoStart idx = mem isoStart idx ∧ mem4 isoLen idx = mem isoLen idx) :
    let partOf' : Fin n → Fin (2 ^ (j + 1)) := fun v ↦
      ⟨(partOfBis v).1, Nat.lt_of_lt_of_eq (partOfBis v).2 (by rw [pow_succ, mul_comm])⟩
    IsoPoolInv mem4 leftDel rightDel isoPool isoStart isoLen t (j + 1)
      (isoPoolEnd + newIsoTotal) partOf' := by
  intro partOf'
  let P := 2 ^ j
  let N_act := mem actOff P
  have h2P_eq : 2 * P = 2 ^ (j + 1) := by dsimp [P]; rw [pow_succ, mul_comm]
  set rem' := 2 ^ (t - (j + 1))
  have hRemMul : 2 * rem' = 2 ^ (t - j) := by
    rw [show t - j = (t - (j + 1)) + 1 by omega, pow_succ, mul_comm]
  have hPowMul : 2 * P * rem' = 2 ^ t := by
    rw [h2P_eq, ← pow_add, show j + 1 + (t - (j + 1)) = t by omega]
  have hIsoFrom : ∀ k, isoPoolEnd ≤ k → k < isoPoolEnd + newIsoTotal →
      ∃ c < 2 * P, ∃ idx,
        mem actOff (c / 2) ≤ idx ∧ idx < mem actOff (c / 2 + 1) ∧
        f (c % 2) 0 idx = 1 ∧
        isoPoolEnd + (∑ i ∈ Finset.range c, isoLenFn i) +
          ((∑ i ∈ Finset.range idx, f (c % 2) 0 i) -
            ∑ i ∈ Finset.range (mem actOff (c / 2)), f (c % 2) 0 i) = k ∧
        mem4 isoPool k = mem actData idx := by
    intro k hk1 hk2
    rcases exists_interval_of_prefixSum (g := isoLenFn) (K := 2 * P)
        (k := k - isoPoolEnd) (by rw [← hNewIsoTotal]; omega) with ⟨c, hc2P, hc1, hc2⟩
    have hpP : c / 2 < P := by omega
    have hSc := hIsoSc (c / 2) hpP
    by_cases hEv : c % 2 = 0
    · have hcEq : c = 2 * (c / 2) := by omega
      have hc1Eq : c + 1 = 2 * (c / 2) + 1 := by omega
      rw [hcEq] at hc1; rw [hc1Eq] at hc2
      rcases hSc.2.2.1 k (by omega) (by omega) with ⟨idx, a1, a2, a3, a4, a5⟩
      have hDiv : (2 * (c / 2)) / 2 = c / 2 := by omega
      exact ⟨c, hc2P, idx, a1, a2, hEv.symm ▸ a3, by rw [hEv, hcEq, hDiv]; exact a4, a5⟩
    · have hMod : c % 2 = 1 := by omega
      have hcEq : c = 2 * (c / 2) + 1 := by omega
      have hc1Eq : c + 1 = 2 * (c / 2) + 2 := by omega
      rw [hcEq] at hc1; rw [hc1Eq] at hc2
      rcases hSc.2.2.2 k (by omega) (by omega) with ⟨idx, a1, a2, a3, a4, a5⟩
      have hDiv : (2 * (c / 2) + 1) / 2 = c / 2 := by omega
      exact ⟨c, hc2P, idx, a1, a2, hMod.symm ▸ a3, by rw [hMod, hcEq, hDiv]; exact a4, a5⟩
  have hSlotOld : ∀ q < 2 ^ t, ∀ ℓ ≤ t, (ℓ ≠ j + 1 ∨ q % rem' ≠ 0) →
      mem4 isoStart (q * (t + 1) + ℓ) = mem isoStart (q * (t + 1) + ℓ) ∧
      mem4 isoLen (q * (t + 1) + ℓ) = mem isoLen (q * (t + 1) + ℓ) := by
    intro q _ ℓ hℓ hOr
    have hNot : ∀ c < 2 * P, q * (t + 1) + ℓ ≠ (c * rem') * (t + 1) + (j + 1) := fun c _ hEq ↦ by
      have hMod : (q * (t + 1) + ℓ) % (t + 1) = ((c * rem') * (t + 1) + (j + 1)) % (t + 1) :=
        congrArg (· % (t + 1)) hEq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hMod
      have hQEq : q = c * rem' :=
        Nat.eq_of_mul_eq_mul_right (by omega) (show q * (t + 1) = (c * rem') * (t + 1) by omega)
      rcases hOr with hNe | hModNe
      · exact hNe hMod
      · rw [hQEq, Nat.mul_mod_left] at hModNe; exact hModNe rfl
    exact hOtherSlots (q * (t + 1) + ℓ) hNot
  have hPoolLt' : ∀ idx < isoPoolEnd + newIsoTotal, mem4 isoPool idx < n := fun idx hi ↦ by
    by_cases hOld : idx < isoPoolEnd
    · rw [hOldPoolEq idx hOld]; exact hIso.pool_lt idx hOld
    · rcases hIsoFrom idx (by omega) hi with ⟨c, hc, i, a1, a2, _, _, hEq⟩
      rw [hEq]; exact hInv.act_lt ⟨c / 2, by omega⟩ i a1 a2
  have hPoolIso' : ∀ idx < isoPoolEnd + newIsoTotal,
      mem4 leftDel (mem4 isoPool idx) = mem4 rightDel (mem4 isoPool idx) := fun idx hi ↦ by
    rw [hM2, hM3]
    by_cases hOld : idx < isoPoolEnd
    · rw [hOldPoolEq idx hOld]
      exact (hIsoStay ⟨mem isoPool idx, hIso.pool_lt idx hOld⟩ (hIso.pool_iso idx hOld)).2
    · rcases hIsoFrom idx (by omega) hi with ⟨c, hc, i, a1, a2, hF, _, hEq⟩
      rw [hEq]
      have hiLt : i < N_act := lt_of_lt_of_le a2 (hInv.act_off_mono_le (by omega) (le_refl P))
      have hNotLt := ((hfChar i hiLt (c % 2) 0).mp hF).2
      have hdb := hOrd1.del_bounds ⟨mem actData i, hInv.act_lt ⟨c / 2, by omega⟩ i a1 a2⟩
      dsimp only at hdb
      by_cases hLt : mem1 leftDel (mem actData i) < mem1 rightDel (mem actData i)
      · simp [hLt] at hNotLt
      · omega
  have hPoolNodup' : ∀ i₁ < isoPoolEnd + newIsoTotal, ∀ i₂ < isoPoolEnd + newIsoTotal,
      mem4 isoPool i₁ = mem4 isoPool i₂ → i₁ = i₂ := by
    intro i₁ h1 i₂ h2 hEq
    by_cases ho1 : i₁ < isoPoolEnd <;> by_cases ho2 : i₂ < isoPoolEnd
    · rw [hOldPoolEq i₁ ho1, hOldPoolEq i₂ ho2] at hEq
      exact hIso.pool_nodup i₁ ho1 i₂ ho2 hEq
    · rw [hOldPoolEq i₁ ho1] at hEq
      rcases hIsoFrom i₂ (by omega) h2 with ⟨c, hc, idx, a1, a2, _, _, hEq2⟩
      rw [hEq2] at hEq
      have hvLt := hInv.act_lt ⟨c / 2, by omega⟩ idx a1 a2
      have hAct := ((hInv.act_mem ⟨c / 2, by omega⟩ ⟨mem actData idx, hvLt⟩).mp
        ⟨idx, a1, a2, rfl⟩).2
      dsimp only at hAct
      have hIso1 := hIso.pool_iso i₁ ho1
      rw [hEq] at hIso1; omega
    · rw [hOldPoolEq i₂ ho2] at hEq
      rcases hIsoFrom i₁ (by omega) h1 with ⟨c, hc, idx, a1, a2, _, _, hEq1⟩
      rw [hEq1] at hEq
      have hvLt := hInv.act_lt ⟨c / 2, by omega⟩ idx a1 a2
      have hAct := ((hInv.act_mem ⟨c / 2, by omega⟩ ⟨mem actData idx, hvLt⟩).mp
        ⟨idx, a1, a2, rfl⟩).2
      dsimp only at hAct
      have hIso2 := hIso.pool_iso i₂ ho2
      rw [← hEq] at hIso2; omega
    · rcases hIsoFrom i₁ (by omega) h1 with ⟨c₁, hc1, idx₁, a1, a2, hF1, hK1, hEq1⟩
      rcases hIsoFrom i₂ (by omega) h2 with ⟨c₂, hc2, idx₂, b1, b2, hF2, hK2, hEq2⟩
      have hvEq : mem actData idx₁ = mem actData idx₂ := hEq1.symm.trans (hEq.trans hEq2)
      have hvLt := hInv.act_lt ⟨c₁ / 2, by omega⟩ idx₁ a1 a2
      have hp1 := ((hInv.act_mem ⟨c₁ / 2, by omega⟩ ⟨mem actData idx₁, hvLt⟩).mp
        ⟨idx₁, a1, a2, rfl⟩).1
      have hp2 := ((hInv.act_mem ⟨c₂ / 2, by omega⟩ ⟨mem actData idx₁, hvLt⟩).mp
        ⟨idx₂, b1, b2, hvEq.symm⟩).1
      have hpEq : c₁ / 2 = c₂ / 2 := congrArg Fin.val (hp1.symm.trans hp2)
      have hIdxEq : idx₁ = idx₂ := hInv.act_nodup ⟨c₁ / 2, by omega⟩ idx₁ idx₂ a1 a2
        (hpEq ▸ b1) (hpEq ▸ b2) hvEq
      subst hIdxEq
      have hiLt : idx₁ < N_act := lt_of_lt_of_le a2 (hInv.act_off_mono_le (by omega) (le_refl P))
      have hModEq : c₁ % 2 = c₂ % 2 :=
        ((hfChar idx₁ hiLt (c₁ % 2) 0).mp hF1).1.symm.trans ((hfChar idx₁ hiLt (c₂ % 2) 0).mp hF2).1
      have hcEq : c₁ = c₂ := by omega
      subst hcEq
      exact hK1.symm.trans hK2
  have hEndLe' : isoPoolEnd + newIsoTotal ≤ n := by
    let emb : Fin (isoPoolEnd + newIsoTotal) → Fin n :=
      fun i ↦ ⟨mem4 isoPool i.1, hPoolLt' i.1 i.2⟩
    have hInj : Function.Injective emb := fun i₁ i₂ h ↦
      Fin.ext (hPoolNodup' i₁.1 i₁.2 i₂.1 i₂.2 (congrArg Fin.val h))
    simpa using Fintype.card_le_of_injective emb hInj
  refine ⟨hjt, hEndLe', hPoolLt', hPoolNodup', hPoolIso', ?_, ?_, ?_, ?_, ?_⟩
  · -- `slot_bounds`
    intro q hq ℓ hℓ
    by_cases hNew : ℓ = j + 1 ∧ q % rem' = 0
    · rcases hNew with ⟨rfl, hMod⟩
      have hc2P : q / rem' < 2 * P :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by rw [hPowMul]; exact hq)
      have hQEq : q = (q / rem') * rem' :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod)).symm
      have hSl := hSlots (q / rem') hc2P
      dsimp only at hSl; rw [← hQEq] at hSl
      rw [hSl.1, hSl.2]
      have hNext : (∑ i ∈ Finset.range (q / rem'), isoLenFn i) + isoLenFn (q / rem') =
          ∑ i ∈ Finset.range (q / rem' + 1), isoLenFn i := (Finset.sum_range_succ _ _).symm
      have hLe : ∑ i ∈ Finset.range (q / rem' + 1), isoLenFn i ≤ newIsoTotal := by
        rw [hNewIsoTotal]; exact prefixSum_mono (by omega)
      omega
    · have hO := hSlotOld q hq ℓ hℓ (not_and_or.mp hNew)
      rw [hO.1, hO.2]
      exact le_trans (hIso.slot_bounds q hq ℓ hℓ) (Nat.le_add_right _ _)
  · -- `slot_zero_of_gt`
    intro q hq ℓ hℓ hgt
    have hO := hSlotOld q hq ℓ hℓ (Or.inl (by omega))
    rw [hO.2]; exact hIso.slot_zero_of_gt q hq ℓ hℓ (by omega)
  · -- `slot_aligned`
    intro q hq ℓ hℓ hPos
    by_contra hModNe
    have hO := hSlotOld q hq ℓ hℓ (Or.inr hModNe)
    rw [hO.2] at hPos
    have hOldMod := hIso.slot_aligned q hq ℓ hℓ hPos
    have hDiv : rem' ∣ 2 ^ (t - j) := ⟨2, by rw [← hRemMul, mul_comm]⟩
    exact hModNe (Nat.mod_eq_zero_of_dvd (dvd_trans hDiv (Nat.dvd_of_mod_eq_zero hOldMod)))
  · -- `slot_disj`
    intro q₁ hq1 ℓ₁ hℓ1 q₂ hq2 ℓ₂ hℓ2 hne idx a1 a2 b1 b2
    by_cases h1 : ℓ₁ = j + 1 ∧ q₁ % rem' = 0 <;> by_cases h2 : ℓ₂ = j + 1 ∧ q₂ % rem' = 0
    · rcases h1 with ⟨rfl, hMod1⟩; rcases h2 with ⟨rfl, hMod2⟩
      have hqNe : q₁ ≠ q₂ := by
        rcases hne with h | h
        · exact h
        · exact absurd rfl h
      have hPos : 0 < rem' := Nat.pow_pos (by omega)
      have hc1 : q₁ / rem' < 2 * P := (Nat.div_lt_iff_lt_mul hPos).mpr (by rw [hPowMul]; exact hq1)
      have hc2 : q₂ / rem' < 2 * P := (Nat.div_lt_iff_lt_mul hPos).mpr (by rw [hPowMul]; exact hq2)
      have hQ1 : q₁ = (q₁ / rem') * rem' :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod1)).symm
      have hQ2 : q₂ = (q₂ / rem') * rem' :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod2)).symm
      have hcNe : q₁ / rem' ≠ q₂ / rem' := fun h ↦ hqNe (by rw [hQ1, hQ2, h])
      have hS1 := hSlots (q₁ / rem') hc1; have hS2 := hSlots (q₂ / rem') hc2
      dsimp only at hS1 hS2; rw [← hQ1] at hS1; rw [← hQ2] at hS2
      rw [hS1.1] at a1; rw [hS1.1, hS1.2] at a2
      rw [hS2.1] at b1; rw [hS2.1, hS2.2] at b2
      have hSucc1 : (∑ i ∈ Finset.range (q₁ / rem'), isoLenFn i) + isoLenFn (q₁ / rem') =
          ∑ i ∈ Finset.range (q₁ / rem' + 1), isoLenFn i := (Finset.sum_range_succ _ _).symm
      have hSucc2 : (∑ i ∈ Finset.range (q₂ / rem'), isoLenFn i) + isoLenFn (q₂ / rem') =
          ∑ i ∈ Finset.range (q₂ / rem' + 1), isoLenFn i := (Finset.sum_range_succ _ _).symm
      rcases lt_or_gt_of_ne hcNe with hlt | hgt
      · have := prefixSum_mono (f := isoLenFn) (show q₁ / rem' + 1 ≤ q₂ / rem' by omega); omega
      · have := prefixSum_mono (f := isoLenFn) (show q₂ / rem' + 1 ≤ q₁ / rem' by omega); omega
    · rcases h1 with ⟨rfl, hMod1⟩
      have hPos : 0 < rem' := Nat.pow_pos (by omega)
      have hc1 : q₁ / rem' < 2 * P := (Nat.div_lt_iff_lt_mul hPos).mpr (by rw [hPowMul]; exact hq1)
      have hQ1 : q₁ = (q₁ / rem') * rem' :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod1)).symm
      have hS1 := hSlots (q₁ / rem') hc1
      dsimp only at hS1; rw [← hQ1] at hS1; rw [hS1.1] at a1
      have hO2 := hSlotOld q₂ hq2 ℓ₂ hℓ2 (not_and_or.mp h2)
      rw [hO2.1, hO2.2] at b2
      have hBnd2 := hIso.slot_bounds q₂ hq2 ℓ₂ hℓ2
      omega
    · rcases h2 with ⟨rfl, hMod2⟩
      have hPos : 0 < rem' := Nat.pow_pos (by omega)
      have hc2 : q₂ / rem' < 2 * P := (Nat.div_lt_iff_lt_mul hPos).mpr (by rw [hPowMul]; exact hq2)
      have hQ2 : q₂ = (q₂ / rem') * rem' :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod2)).symm
      have hS2 := hSlots (q₂ / rem') hc2
      dsimp only at hS2; rw [← hQ2] at hS2; rw [hS2.1] at b1
      have hO1 := hSlotOld q₁ hq1 ℓ₁ hℓ1 (not_and_or.mp h1)
      rw [hO1.1, hO1.2] at a2
      have hBnd1 := hIso.slot_bounds q₁ hq1 ℓ₁ hℓ1
      omega
    · have hO1 := hSlotOld q₁ hq1 ℓ₁ hℓ1 (not_and_or.mp h1)
      have hO2 := hSlotOld q₂ hq2 ℓ₂ hℓ2 (not_and_or.mp h2)
      rw [hO1.1] at a1; rw [hO1.1, hO1.2] at a2
      rw [hO2.1] at b1; rw [hO2.1, hO2.2] at b2
      exact hIso.slot_disj q₁ hq1 ℓ₁ hℓ1 q₂ hq2 ℓ₂ hℓ2 hne idx a1 a2 b1 b2
  · -- `slot_mem`
    intro c v
    have hc2P : c.1 < 2 * P := by omega
    have hpP : c.1 / 2 < P := by omega
    have hQlt : c.1 * rem' < 2 ^ t := by
      have h1 : (c.1 + 1) * rem' ≤ 2 * P * rem' := Nat.mul_le_mul_right rem' hc2P
      have hPos : 1 ≤ rem' := Nat.one_le_pow _ 2 (by omega)
      rw [hPowMul, Nat.add_mul, one_mul] at h1; omega
    have hSlotNew := hSlots c.1 hc2P
    dsimp only at hSlotNew
    constructor
    · rintro ⟨ℓ, hℓ, r, hr, hvEq⟩
      by_cases hNewL : ℓ = j + 1
      · subst hNewL
        rw [hSlotNew.2] at hr; rw [hSlotNew.1] at hvEq
        have hIsoLe : (∑ i ∈ Finset.range c.1, isoLenFn i) + isoLenFn c.1 ≤ newIsoTotal := by
          rw [← Finset.sum_range_succ, hNewIsoTotal]; exact prefixSum_mono (by omega)
        set k := isoPoolEnd + (∑ i ∈ Finset.range c.1, isoLenFn i) + r
        have hSc := hIsoSc (c.1 / 2) hpP
        have hFromC : ∃ idx, mem actOff (c.1 / 2) ≤ idx ∧ idx < mem actOff (c.1 / 2 + 1) ∧
            f (c.1 % 2) 0 idx = 1 ∧ mem4 isoPool k = mem actData idx := by
          by_cases hEv : c.1 % 2 = 0
          · have hcEq : c.1 = 2 * (c.1 / 2) := by omega
            have hSumEq := congrArg (fun x ↦ ∑ i ∈ Finset.range x, isoLenFn i) hcEq
            have hLenEq := congrArg isoLenFn hcEq
            have hSucc : ∑ i ∈ Finset.range (2 * (c.1 / 2) + 1), isoLenFn i =
                (∑ i ∈ Finset.range (2 * (c.1 / 2)), isoLenFn i) + isoLenFn (2 * (c.1 / 2)) :=
              Finset.sum_range_succ _ _
            rcases hSc.2.2.1 k (by dsimp only [k]; rw [hSumEq]; omega)
                (by dsimp only [k]; rw [hSucc, ← hSumEq, ← hLenEq]; omega) with
              ⟨idx, a1, a2, a3, _, a5⟩
            exact ⟨idx, a1, a2, by simpa [hEv] using a3, a5⟩
          · have hMod : c.1 % 2 = 1 := by omega
            have hcEq : c.1 = 2 * (c.1 / 2) + 1 := by omega
            have hSumEq := congrArg (fun x ↦ ∑ i ∈ Finset.range x, isoLenFn i) hcEq
            have hLenEq := congrArg isoLenFn hcEq
            have hSucc : ∑ i ∈ Finset.range (2 * (c.1 / 2) + 2), isoLenFn i =
                (∑ i ∈ Finset.range (2 * (c.1 / 2) + 1), isoLenFn i) +
                  isoLenFn (2 * (c.1 / 2) + 1) := Finset.sum_range_succ _ _
            rcases hSc.2.2.2 k (by dsimp only [k]; rw [hSumEq]; omega)
                (by dsimp only [k]; rw [hSucc, ← hSumEq, ← hLenEq]; omega) with
              ⟨idx, a1, a2, a3, _, a5⟩
            exact ⟨idx, a1, a2, by simpa [hMod] using a3, a5⟩
        rcases hFromC with ⟨idx, a1, a2, hF, hKeq⟩
        have hIdxLt : idx < N_act := lt_of_lt_of_le a2 (hInv.act_off_mono_le (by omega) (le_refl P))
        have hV0 : mem actData idx = v.1 := hKeq.symm.trans (by simpa [k, add_assoc] using hvEq)
        have hOldMem := (hInv.act_mem ⟨c.1 / 2, hpP⟩ v).mp ⟨idx, a1, a2, hV0⟩
        have hSideV := ((hfChar idx hIdxLt (c.1 % 2) 0).mp hF).1
        rw [hV0] at hSideV
        have hPv := (hActSide v hOldMem.2).2
        have hOldVal : (partOf v).1 = c.1 / 2 := congrArg Fin.val hOldMem.1
        rw [hOldVal, hSideV] at hPv
        have hIsoV := hPoolIso' k (by dsimp [k]; omega)
        rw [show mem4 isoPool k = v.1 from by simpa [k, add_assoc] using hvEq] at hIsoV
        exact ⟨Fin.ext (by change (partOfBis v).1 = c.1; omega), hIsoV⟩
      · have hO := hSlotOld (c.1 * rem') hQlt ℓ hℓ (Or.inl hNewL)
        rw [hO.2] at hr; rw [hO.1] at hvEq
        have hAlign := hIso.slot_aligned (c.1 * rem') hQlt ℓ hℓ (by omega)
        have hEven : c.1 % 2 = 0 := by
          have hDiv : 2 * rem' ∣ c.1 * rem' := by rw [hRemMul]; exact Nat.dvd_of_mod_eq_zero hAlign
          rcases hDiv with ⟨q, hq⟩
          have : c.1 = 2 * q := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega))
            (by linarith : c.1 * rem' = (2 * q) * rem')
          omega
        have hQOld : c.1 * rem' = (c.1 / 2) * 2 ^ (t - j) := by
          rw [← hRemMul]
          calc c.1 * rem' = (2 * (c.1 / 2)) * rem' :=
                congrArg (· * rem') (show c.1 = 2 * (c.1 / 2) by omega)
            _ = (c.1 / 2) * (2 * rem') := by rw [mul_comm 2, mul_assoc]
        have hIdxLt : mem isoStart ((c.1 * rem') * (t + 1) + ℓ) + r < isoPoolEnd := by
          have := hIso.slot_bounds (c.1 * rem') hQlt ℓ hℓ; omega
        rw [hOldPoolEq _ hIdxLt] at hvEq
        rw [hQOld] at hr hvEq
        have hOldIso := (hIso.slot_mem ⟨c.1 / 2, hpP⟩ v).mp ⟨ℓ, hℓ, r, hr, hvEq⟩
        have hStay := hIsoStay v hOldIso.2
        have hOldVal : (partOf v).1 = c.1 / 2 := congrArg Fin.val hOldIso.1
        exact ⟨Fin.ext (by change (partOfBis v).1 = c.1; rw [hStay.1, hOldVal]; omega),
          by rw [hM2, hM3]; exact hStay.2⟩
    · rintro ⟨hPv, hIsoV⟩
      rw [hM2, hM3] at hIsoV
      by_cases hOldIso : mem leftDel v.1 = mem rightDel v.1
      · have hStay := hIsoStay v hOldIso
        have hStay1 := hStay.1
        have hVal : (partOfBis v).1 = c.1 := congrArg Fin.val hPv
        have hEven : c.1 % 2 = 0 := by omega
        have hOldP : partOf v = ⟨c.1 / 2, hpP⟩ := Fin.ext (by change (partOf v).1 = c.1 / 2; omega)
        rcases (hIso.slot_mem ⟨c.1 / 2, hpP⟩ v).mpr ⟨hOldP, hOldIso⟩ with ⟨ℓ, hℓ, r, hr, hvEq⟩
        dsimp only at hr hvEq
        have hQOld : c.1 * rem' = (c.1 / 2) * 2 ^ (t - j) := by
          rw [← hRemMul]
          calc c.1 * rem' = (2 * (c.1 / 2)) * rem' :=
                congrArg (· * rem') (show c.1 = 2 * (c.1 / 2) by omega)
            _ = (c.1 / 2) * (2 * rem') := by rw [mul_comm 2, mul_assoc]
        have hℓLe : ℓ ≤ j := by
          by_contra hGt
          have hz := hIso.slot_zero_of_gt ((c.1 / 2) * 2 ^ (t - j)) (by omega) ℓ hℓ (by omega)
          omega
        have hO := hSlotOld (c.1 * rem') hQlt ℓ hℓ (Or.inl (by omega))
        have hIdxLt : mem isoStart ((c.1 * rem') * (t + 1) + ℓ) + r < isoPoolEnd := by
          have := hIso.slot_bounds (c.1 * rem') hQlt ℓ hℓ; rw [hQOld] at this ⊢; omega
        refine ⟨ℓ, hℓ, r, by rw [hO.2, hQOld]; exact hr, ?_⟩
        rw [hO.1, hOldPoolEq _ hIdxLt, hQOld]; exact hvEq
      · have hOldAct : mem leftDel v.1 < mem rightDel v.1 := by
          have := hInv.del_bounds v; omega
        have hOldP : partOf v = ⟨c.1 / 2, hpP⟩ := Fin.ext (by
          have hdVal := hPartDivBis v
          have hVal : (partOfBis v).1 = c.1 := congrArg Fin.val hPv
          change (partOf v).1 = c.1 / 2; omega)
        rcases (hInv.act_mem ⟨c.1 / 2, hpP⟩ v).mpr ⟨hOldP, hOldAct⟩ with ⟨idx, a1, a2, hv0⟩
        dsimp only at a1 a2
        have hIdxLt : idx < N_act := lt_of_lt_of_le a2 (hInv.act_off_mono_le (by omega) (le_refl P))
        have hSideV : mem1 sideArr v.1 = c.1 % 2 := by
          have hS := (hActSide v hOldAct).1
          have hVal : (partOfBis v).1 = c.1 := congrArg Fin.val hPv; omega
        have hF : f (c.1 % 2) 0 idx = 1 :=
          (hfChar idx hIdxLt (c.1 % 2) 0).mpr ⟨hv0.symm ▸ hSideV, by simp [hv0, hIsoV]⟩
        have hMo := prefixSum_mono (f := f (c.1 % 2) 0) a1
        have hLt := prefixSum_lt_of_one (f := f (c.1 % 2) 0) a2 hF
        set r := (∑ i ∈ Finset.range idx, f (c.1 % 2) 0 i) -
          ∑ i ∈ Finset.range (mem actOff (c.1 / 2)), f (c.1 % 2) 0 i
        have hLenC := hIsoLenDef c.1 hc2P
        have hSc := hIsoSc (c.1 / 2) hpP
        refine ⟨j + 1, hjt, r, by rw [hSlotNew.2, hLenC]; dsimp only [r]; omega, ?_⟩
        rw [hSlotNew.1]
        by_cases hEv : c.1 % 2 = 0
        · have hcEq : c.1 = 2 * (c.1 / 2) := by omega
          have hDiv : (2 * (c.1 / 2)) / 2 = c.1 / 2 := by omega
          dsimp only [r]; rw [hEv, hcEq, hDiv]
          simpa [add_assoc] using (hSc.1 idx a1 a2 (by simpa [hEv] using hF)).trans hv0
        · have hMod : c.1 % 2 = 1 := by omega
          have hcEq : c.1 = 2 * (c.1 / 2) + 1 := by omega
          have hDiv : (2 * (c.1 / 2) + 1) / 2 = c.1 / 2 := by omega
          dsimp only [r]; rw [hMod, hcEq, hDiv]
          simpa [add_assoc] using (hSc.2.1 idx a1 a2 (by simpa [hMod] using hF)).trans hv0

/-- Exact specification of one complete bisection level step (`j → j + 1`) on a CREW PRAM. -/
theorem eval_aggLevelStepProg {w n t j isoPoolEnd : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {partOf : Fin n → Fin (2 ^ j)} {s : PRAMState}
    (hw : 4 ≤ w) (hjt : j < t)
    (hBound : 32 * (n + 2 * G.edgeFinset.card + 2 ^ t * (t + 1) + 2) < 2 ^ w)
    (he2 : s.env 2 = 2 ^ j) (he3 : s.env 3 = isoPoolEnd) (he4 : s.env 4 = t)
    (he5 : s.env 5 = j) (he6 : s.env 6 = t + 1) (he7 : s.env 7 = 2 ^ t)
    (hDisj : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], a ≠ b → s.arrEnv a ≠ s.arrEnv b)
    (hFresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hInv : LevelPartitionInv G w s.mem (s.arrEnv 10) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      (s.arrEnv 7) (s.arrEnv 0) (2 ^ j) partOf)
    (hIso : IsoPoolInv s.mem (s.arrEnv 2) (s.arrEnv 3) (s.arrEnv 11) (s.arrEnv 12) (s.arrEnv 13)
      t j isoPoolEnd partOf) :
    let M := ∑ p : Fin (2 ^ j), inducedEdgeCount G (partSet partOf p)
    ∃ s' W D R T, ∃ partOf' : Fin n → Fin (2 ^ (j + 1)), ∃ isoPoolEnd' : ℕ,
      Eval .crew w aggLevelStepProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 2 = 2 ^ (j + 1) ∧ s'.env 3 = isoPoolEnd' ∧ s'.env 4 = t ∧
      s'.env 5 = j ∧ s'.env 6 = t + 1 ∧ s'.env 7 = 2 ^ t ∧
      (∀ r ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13], s'.arrEnv r = s.arrEnv r) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 7) ∧
      (∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
        ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], a ≠ b → s'.arrEnv a ≠ s'.arrEnv b) ∧
      (∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv reg)) ∧
      (∀ aid k, ¬ AllocUnder s.scope s.nextArr aid →
        (∀ r ∈ [1, 2, 3, 4, 5, 6, 11, 12, 13], aid ≠ s.arrEnv r) →
        s'.mem aid k = s.mem aid k) ∧
      LevelPartitionInv G w s'.mem (s'.arrEnv 10) (s'.arrEnv 1) (s'.arrEnv 2) (s'.arrEnv 3)
        (s'.arrEnv 7) (s'.arrEnv 0) (2 ^ (j + 1)) partOf' ∧
      IsoPoolInv s'.mem (s'.arrEnv 2) (s'.arrEnv 3) (s'.arrEnv 11) (s'.arrEnv 12) (s'.arrEnv 13)
        t (j + 1) isoPoolEnd' partOf' ∧
      6 * (∑ c : Fin (2 ^ (j + 1)), inducedEdgeCount G (partSet partOf' c)) ≤ 5 * M ∧
      W ≤ 1170000 * (M + 2 ^ j + 1) ∧
      D ≤ 16000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) +
        400 * (j + 2) := by
  intro M
  let P := 2 ^ j
  set m := G.edgeFinset.card
  set N_act := s.mem (s.arrEnv 7) P
  have h2P_eq : 2 * P = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
  have h2PLe : 2 * P ≤ 2 ^ t := by
    rw [h2P_eq]; exact Nat.pow_le_pow_right (by omega) hjt
  have h2PLeSlots : 2 * P ≤ 2 ^ t * (t + 1) :=
    le_trans h2PLe (Nat.le_mul_of_pos_right _ (by omega))
  have hNLeN : N_act ≤ n := hInv.act_off_end
  have hNLe2M : N_act ≤ 2 * M := hInv.act_end_le_two_mul_sum_edges
  have hIsoEndLe : isoPoolEnd ≤ n := hIso.end_le
  -- Step 1: `aggLevelBisectProg`
  have hDisjB : ∀ a ∈ [1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10], a ≠ b →
      s.arrEnv a ≠ s.arrEnv b := fun a ha b hb hab ↦
    hDisj a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      b (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hab
  have hFreshB : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10],
      ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg) := fun reg hreg ↦
    hFresh reg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  rcases eval_aggLevelBisectProg (w := w) (n := n) (P := P) (G := G) (partOf := partOf) (s := s)
      hw he2 (by omega) hDisjB hFreshB hInv with
    ⟨s1, W1, D1, R1, T1, partOfBis, hE1, hs1Sc, hs1Nx, hs1Env, hs1Arr, hs1Pres, hOrd1,
      hPartDivBis, hIsoStay, hActSide, hDecayBis, hW1, hD1⟩
  let partOf' : Fin n → Fin (2 ^ (j + 1)) :=
    fun v ↦ ⟨(partOfBis v).1, by have := (partOfBis v).isLt; omega⟩
  have hPartVal : ∀ v : Fin n, (partOf' v).1 = (partOfBis v).1 := fun _ ↦ rfl
  have hPres1Pers : ∀ r ∈ [0, 7, 10, 11, 12, 13], ∀ k, s1.mem (s.arrEnv r) k =
    s.mem (s.arrEnv r) k :=
    fun r hr k ↦
      have hMem12 : r ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hNe : ∀ a ∈ [1, 2, 3, 4, 5, 6], s.arrEnv r ≠ s.arrEnv a := fun a ha ↦
        hDisj r hMem12 a (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ha
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      hs1Pres _ k (hFresh r hMem12) (hNe 1 (by decide)) (hNe 2 (by decide))
        (hNe 3 (by decide)) (hNe 4 (by decide)) (hNe 5 (by decide)) (hNe 6 (by decide))
  -- Global properties of old `actData[0..N_act)`
  have hActIdx : ∀ idx < N_act,
      ∃ p : Fin P, s.mem (s.arrEnv 7) p.1 ≤ idx ∧ idx < s.mem (s.arrEnv 7) (p.1 + 1) ∧
        ∃ hv : s.mem (s.arrEnv 0) idx < n,
          let v : Fin n := ⟨s.mem (s.arrEnv 0) idx, hv⟩
          partOf v = p ∧ s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by
    intro idx hidx
    let g : ℕ → ℕ := fun p ↦ s.mem (s.arrEnv 7) (p + 1) - s.mem (s.arrEnv 7) p
    have hSumG : ∀ k ≤ P, ∑ i ∈ Finset.range k, g i = s.mem (s.arrEnv 7) k := fun k hk ↦ by
      rw [sum_telescoping_sub (fun p hp ↦ hInv.act_off_mono p (by omega)), hInv.act_off_zero]
      omega
    rcases exists_interval_of_prefixSum (g := g) (K :=
      P) (by rw [hSumG P (le_refl P)]; exact hidx) with
      ⟨p, hpP, h1, h2⟩
    rw [hSumG p (le_of_lt hpP)] at h1
    rw [hSumG (p + 1) (by omega)] at h2
    have hvLt : s.mem (s.arrEnv 0) idx < n := hInv.act_lt ⟨p, hpP⟩ idx h1 h2
    have hMem := (hInv.act_mem ⟨p, hpP⟩ ⟨s.mem (s.arrEnv 0) idx, hvLt⟩).mp ⟨idx, h1, h2, rfl⟩
    exact ⟨⟨p, hpP⟩, h1, h2, hvLt, hMem⟩
  -- Step 2: `aggLevelClassifyProg`
  have hFresh1 : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv reg) := fun reg hreg hA ↦
    hFresh reg hreg (hs1Arr ▸ AllocUnder.mono (by omega) (hs1Sc ▸ hA))
  rcases eval_aggLevelClassifyProg (w := w) (n := n) (P := P) (N_act := N_act) (s := s1) hw
      (by rw [hs1Env, he2]) (by rw [hs1Arr, hPres1Pers 7 (by decide)]) (by omega)
      (fun reg hreg ↦ hFresh1 reg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
        rcases hreg with rfl | rfl | rfl | rfl <;> simp))
      (fun idx hi ↦ by
        rw [hs1Arr, hPres1Pers 0 (by decide)]; rcases hActIdx idx hi with ⟨_, _, _, hv,
          _⟩; exact hv)
      (fun idx hi ↦ by
        rw [hs1Arr, hPres1Pers 0 (by decide)]
        rcases hActIdx idx hi with ⟨_, _, _, hv, _⟩
        have hdb := hOrd1.del_bounds ⟨s.mem (s.arrEnv 0) idx, hv⟩
        have hlt := hOrd1.csr.off_lt (show s.mem (s.arrEnv 0) idx + 1 ≤ n by omega)
        exact ⟨lt_of_le_of_lt (le_trans hdb.2.1 hdb.2.2) hlt, lt_of_le_of_lt hdb.2.2 hlt⟩)
      (fun idx hi ↦ by
        rw [hs1Arr, hPres1Pers 0 (by decide)]
        rcases hActIdx idx hi with ⟨_, _, _, hv, _, hOldAct⟩
        have hS := (hActSide ⟨s.mem (s.arrEnv 0) idx, hv⟩ hOldAct).1
        dsimp only at hS; rw [hS]
        have : (partOfBis ⟨s.mem (s.arrEnv 0) idx, hv⟩).1 % 2 < 2 := Nat.mod_lt _ (by omega)
        omega) with
    ⟨s2, W2, D2, R2, T2, hE2, hs2Sc, hs2Nx, hs2E8, hs2Env, hs2Arr, hs2FreshNew, hs2Pres,
      hs2Flg, hs2Pre, hW2, hD2⟩
  let f : ℕ → ℕ → ℕ → ℕ := fun ws wa idx ↦
    if s1.mem (s1.arrEnv 6) (s1.mem (s1.arrEnv 0) idx) = ws ∧
       (if s1.mem (s1.arrEnv 2) (s1.mem (s1.arrEnv 0) idx) <
           s1.mem (s1.arrEnv 3) (s1.mem (s1.arrEnv 0) idx) then 1 else 0) = wa
    then 1 else 0
  have hfPart1 : ∀ idx < N_act, f 0 1 idx + f 1 1 idx + f 0 0 idx + f 1 0 idx = 1 := fun idx hi ↦ by
    have hS01 : s1.mem (s1.arrEnv 6) (s1.mem (s1.arrEnv 0) idx) ≤ 1 := by
      rw [hs1Arr, hPres1Pers 0 (by decide)]
      rcases hActIdx idx hi with ⟨_, _, _, hv, _, hOldAct⟩
      have hS := (hActSide ⟨s.mem (s.arrEnv 0) idx, hv⟩ hOldAct).1
      dsimp only at hS; rw [hS]; omega
    dsimp only [f]
    by_cases hLt : s1.mem (s1.arrEnv 2) (s1.mem (s1.arrEnv 0) idx) <
        s1.mem (s1.arrEnv 3) (s1.mem (s1.arrEnv 0) idx) <;>
      by_cases hS : s1.mem (s1.arrEnv 6) (s1.mem (s1.arrEnv 0) idx) = 0
    · simp [hLt, hS]
    · have hS1 : s1.mem (s1.arrEnv 6) (s1.mem (s1.arrEnv 0) idx) = 1 := by omega
      simp [hLt, hS1]
    · simp [hLt, hS]
    · have hS1 : s1.mem (s1.arrEnv 6) (s1.mem (s1.arrEnv 0) idx) = 1 := by omega
      simp [hLt, hS1]
  -- Step 3: `aggLevelCountsProg`
  have hFresh2Pers : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder s2.scope s2.nextArr (s2.arrEnv reg) := fun reg hreg hA ↦ by
    have hEq : s2.arrEnv reg = s1.arrEnv reg := hs2Arr reg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    exact hFresh1 reg hreg (hEq ▸ AllocUnder.mono (le_of_lt hs2Nx) (hs2Sc ▸ hA))
  have hs2ArrPers : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      s2.arrEnv reg = s.arrEnv reg := fun reg hreg ↦
    (hs2Arr reg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).trans
      (by rw [hs1Arr])
  have hs2MemPers : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], ∀ k,
      s2.mem (s.arrEnv reg) k = s1.mem (s.arrEnv reg) k := fun reg hreg k ↦
    hs2Pres (s.arrEnv reg) k (by rw [← hs1Arr]; exact hFresh1 reg hreg)
  rcases eval_aggLevelCountsProg (w := w) (n := n) (P := P) (N_act := N_act) (s := s2)
      (f01 := f 0 1) (f11 := f 1 1) (f00 := f 0 0) (f10 := f 1 0) hw
      (by rw [hs2Env 2 (by omega) (by omega), hs1Env, he2]) (by omega)
      (fun reg hreg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl
        · exact hFresh2Pers 7 (by decide)
        · exact (hs2FreshNew 15 (by omega) (by omega)).2
        · exact (hs2FreshNew 17 (by omega) (by omega)).2
        · exact (hs2FreshNew 19 (by omega) (by omega)).2
        · exact (hs2FreshNew 21 (by omega) (by omega)).2)
      (by rw [hs2ArrPers 7 (by decide), hs2MemPers 7 (by decide),
        hPres1Pers 7 (by decide)]; exact hInv.act_off_zero)
      (fun p hp ↦ by
        rw [hs2ArrPers 7 (by decide), hs2MemPers 7 (by decide), hs2MemPers 7 (by decide),
          hPres1Pers 7 (by decide), hPres1Pers 7 (by decide)]
        exact hInv.act_off_mono p hp)
      (by rw [hs2ArrPers 7 (by decide), hs2MemPers 7 (by decide), hPres1Pers 7 (by decide)])
      hfPart1 hs2Pre with
    ⟨s3, W3, D3, R3, T3, hE3, hs3Sc, hs3Nx, hs3E9, hs3E10, hs3E11, hs3Cons, hs3Env, hs3Arr,
      hs3FreshNew, hs3DisjNew, hs3Pres, hs3Arr2223, hs3Arr2425, hW3, hD3⟩
  let actLen : ℕ → ℕ := fun c ↦
    let lo := s2.mem (s2.arrEnv 7) (c / 2)
    let hi := s2.mem (s2.arrEnv 7) (c / 2 + 1)
    if c % 2 = 0 then (∑ idx ∈ Finset.range hi, f 0 1 idx) - ∑ idx ∈ Finset.range lo, f 0 1 idx
    else (∑ idx ∈ Finset.range hi, f 1 1 idx) - ∑ idx ∈ Finset.range lo, f 1 1 idx
  let isoLenFn : ℕ → ℕ := fun c ↦
    let lo := s2.mem (s2.arrEnv 7) (c / 2)
    let hi := s2.mem (s2.arrEnv 7) (c / 2 + 1)
    if c % 2 = 0 then (∑ idx ∈ Finset.range hi, f 0 0 idx) - ∑ idx ∈ Finset.range lo, f 0 0 idx
    else (∑ idx ∈ Finset.range hi, f 1 0 idx) - ∑ idx ∈ Finset.range lo, f 1 0 idx
  have hs2OffEq : ∀ p, s2.mem (s2.arrEnv 7) p = s.mem (s.arrEnv 7) p := fun p ↦ by
    rw [hs2ArrPers 7 (by decide), hs2MemPers 7 (by decide), hPres1Pers 7 (by decide)]
  -- Step 4: `aggLevelScatterProg`
  have hs3ArrPers : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      s3.arrEnv reg = s.arrEnv reg := fun reg hreg ↦
    (hs3Arr reg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).trans
      (hs2ArrPers reg hreg)
  have hs3MemPers : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], ∀ k,
      s3.mem (s.arrEnv reg) k = s1.mem (s.arrEnv reg) k := fun reg hreg k ↦
    (hs3Pres (s.arrEnv reg) k (by rw [← hs2ArrPers reg hreg]; exact hFresh2Pers reg hreg)).trans
      (hs2MemPers reg hreg k)
  have hs3ArrMid : ∀ reg, 14 ≤ reg → reg ≤ 21 → s3.arrEnv reg = s2.arrEnv reg := fun reg h1 h2 ↦
    hs3Arr reg (by omega)
  have hs3MemMid : ∀ reg, 14 ≤ reg → reg ≤ 21 → ∀ k,
      s3.mem (s3.arrEnv reg) k = s2.mem (s2.arrEnv reg) k := fun reg h1 h2 k ↦ by
    rw [hs3ArrMid reg h1 h2]; exact hs3Pres _ k (hs2FreshNew reg h1 h2).2
  have hDisj3 : ∀ a ∈ [11, 12, 13, 26],
      ∀ b ∈ [0, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26],
      a ≠ b → s3.arrEnv a ≠ s3.arrEnv b := fun a ha b hb hab ↦ by
    by_cases ha26 : a = 26
    · subst ha26
      by_cases hbNew : 22 ≤ b ∧ b ≤ 26
      · exact hs3DisjNew 26 (by omega) (by omega) b hbNew.1 hbNew.2 hab
      · have hA26 : AllocUnder s2.scope s2.nextArr (s3.arrEnv 26) :=
          (hs3FreshNew 26 (by omega) (by omega)).1
        have hNAb : ¬ AllocUnder s2.scope s2.nextArr (s3.arrEnv b) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl
          · exact hs3ArrPers 0 (by decide) ▸ hs2ArrPers 0 (by decide) ▸ hFresh2Pers 0 (by decide)
          · exact hs3ArrPers 7 (by decide) ▸ hs2ArrPers 7 (by decide) ▸ hFresh2Pers 7 (by decide)
          · exact hs3ArrPers 11 (by decide) ▸ hs2ArrPers 11 (by decide) ▸ hFresh2Pers 11 (by decide)
          · exact hs3ArrPers 12 (by decide) ▸ hs2ArrPers 12 (by decide) ▸ hFresh2Pers 12 (by decide)
          · exact hs3ArrPers 13 (by decide) ▸ hs2ArrPers 13 (by decide) ▸ hFresh2Pers 13 (by decide)
          · exact hs3ArrMid 14 (by omega) (by omega) ▸ (hs2FreshNew 14 (by omega) (by omega)).2
          · exact hs3ArrMid 15 (by omega) (by omega) ▸ (hs2FreshNew 15 (by omega) (by omega)).2
          · exact hs3ArrMid 16 (by omega) (by omega) ▸ (hs2FreshNew 16 (by omega) (by omega)).2
          · exact hs3ArrMid 17 (by omega) (by omega) ▸ (hs2FreshNew 17 (by omega) (by omega)).2
          · exact hs3ArrMid 18 (by omega) (by omega) ▸ (hs2FreshNew 18 (by omega) (by omega)).2
          · exact hs3ArrMid 19 (by omega) (by omega) ▸ (hs2FreshNew 19 (by omega) (by omega)).2
          · exact hs3ArrMid 20 (by omega) (by omega) ▸ (hs2FreshNew 20 (by omega) (by omega)).2
          · exact hs3ArrMid 21 (by omega) (by omega) ▸ (hs2FreshNew 21 (by omega) (by omega)).2
          · omega
          · omega
          · omega
          · omega
        exact (AllocUnder.ne_of_not hNAb hA26).symm
    · have haPers : a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd rfl ha26
      have hNAa1 : ¬ AllocUnder s1.scope s1.nextArr (s3.arrEnv a) := by
        rw [hs3ArrPers a haPers, ← hs1Arr]; exact hFresh1 a haPers
      by_cases hbPers : b ∈ [0, 7, 11, 12, 13]
      · rw [hs3ArrPers a haPers, hs3ArrPers b (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbPers ⊢
          rcases hbPers with rfl | rfl | rfl | rfl | rfl <;> simp)]
        exact hDisj a haPers b (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbPers ⊢
          rcases hbPers with rfl | rfl | rfl | rfl | rfl <;> simp) hab
      · have hAb1 : AllocUnder s1.scope s1.nextArr (s3.arrEnv b) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hbPers
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hbPers
          · exact absurd (Or.inr (Or.inl rfl)) hbPers
          · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hbPers
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hbPers
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hbPers
          · exact hs3ArrMid 14 (by omega) (by omega) ▸ (hs2FreshNew 14 (by omega) (by omega)).1
          · exact hs3ArrMid 15 (by omega) (by omega) ▸ (hs2FreshNew 15 (by omega) (by omega)).1
          · exact hs3ArrMid 16 (by omega) (by omega) ▸ (hs2FreshNew 16 (by omega) (by omega)).1
          · exact hs3ArrMid 17 (by omega) (by omega) ▸ (hs2FreshNew 17 (by omega) (by omega)).1
          · exact hs3ArrMid 18 (by omega) (by omega) ▸ (hs2FreshNew 18 (by omega) (by omega)).1
          · exact hs3ArrMid 19 (by omega) (by omega) ▸ (hs2FreshNew 19 (by omega) (by omega)).1
          · exact hs3ArrMid 20 (by omega) (by omega) ▸ (hs2FreshNew 20 (by omega) (by omega)).1
          · exact hs3ArrMid 21 (by omega) (by omega) ▸ (hs2FreshNew 21 (by omega) (by omega)).1
          · exact AllocUnder.mono (le_of_lt hs2Nx)
              (hs2Sc ▸ (hs3FreshNew 23 (by omega) (by omega)).1)
          · exact AllocUnder.mono (le_of_lt hs2Nx)
              (hs2Sc ▸ (hs3FreshNew 24 (by omega) (by omega)).1)
          · exact AllocUnder.mono (le_of_lt hs2Nx)
              (hs2Sc ▸ (hs3FreshNew 25 (by omega) (by omega)).1)
          · exact AllocUnder.mono (le_of_lt hs2Nx)
              (hs2Sc ▸ (hs3FreshNew 26 (by omega) (by omega)).1)
        exact AllocUnder.ne_of_not hNAa1 hAb1
  have hActPlusIso : N_act + isoPoolEnd ≤ n := by
    have hvLtAct : ∀ idx < N_act, s.mem (s.arrEnv 0) idx < n := fun idx hi ↦ by
      rcases hActIdx idx hi with ⟨_, _, _, hv, _⟩; exact hv
    let emb : Fin N_act ⊕ Fin isoPoolEnd → Fin n := fun
      | Sum.inl i => ⟨s.mem (s.arrEnv 0) i.1, hvLtAct i.1 i.2⟩
      | Sum.inr i => ⟨s.mem (s.arrEnv 11) i.1, hIso.pool_lt i.1 i.2⟩
    have hInj : Function.Injective emb := by
      rintro (i₁ | i₁) (i₂ | i₂) h
      · have hEq : s.mem (s.arrEnv 0) i₁.1 = s.mem (s.arrEnv 0) i₂.1 := congrArg Fin.val h
        rcases hActIdx i₁.1 i₁.2 with ⟨p₁, a1, a2, hv1, hM1⟩
        rcases hActIdx i₂.1 i₂.2 with ⟨p₂, b1, b2, _, _⟩
        have hpEq : p₁ = p₂ := hM1.1.symm.trans
          (((hInv.act_mem p₂ ⟨s.mem (s.arrEnv 0) i₁.1, hv1⟩).mp
            ⟨i₂.1, b1, b2, hEq.symm⟩).1)
        subst hpEq
        exact congrArg Sum.inl (Fin.ext (hInv.act_nodup p₁ i₁.1 i₂.1 a1 a2 b1 b2 hEq))
      · have hEq : s.mem (s.arrEnv 0) i₁.1 = s.mem (s.arrEnv 11) i₂.1 := congrArg Fin.val h
        rcases hActIdx i₁.1 i₁.2 with ⟨_, _, _, _, _, hAct1⟩
        have hIso2 := hIso.pool_iso i₂.1 i₂.2
        rw [← hEq] at hIso2; dsimp only at hAct1; omega
      · have hEq : s.mem (s.arrEnv 11) i₁.1 = s.mem (s.arrEnv 0) i₂.1 := congrArg Fin.val h
        rcases hActIdx i₂.1 i₂.2 with ⟨_, _, _, _, _, hAct2⟩
        have hIso1 := hIso.pool_iso i₁.1 i₁.2
        rw [hEq] at hIso1; dsimp only at hAct2; omega
      · exact congrArg Sum.inr (Fin.ext (hIso.pool_nodup i₁.1 i₁.2 i₂.1 i₂.2 (congrArg Fin.val h)))
    simpa [Fintype.card_sum] using Fintype.card_le_of_injective emb hInj
  set nextNAct := s3.env 10
  set newIsoTotal := s3.env 11
  rcases eval_aggLevelScatterProg (w := w) (n := n) (t := t) (j := j) (P := P) (N_act := N_act)
      (isoPoolEnd := isoPoolEnd) (nextNAct := nextNAct) (newIsoTotal := newIsoTotal) (s := s3)
      (f01 := f 0 1) (f11 := f 1 1) (f00 := f 0 0) (f10 := f 1 0)
      (actLen := actLen) (isoLenFn := isoLenFn) hjt rfl (by omega)
      (by rw [hs3Env 2 (by omega) (by omega) (by omega), hs2Env 2 (by omega) (by omega), hs1Env,
        he2])
      (by rw [hs3Env 3 (by omega) (by omega) (by omega), hs2Env 3 (by omega) (by omega), hs1Env,
        he3])
      (by rw [hs3Env 5 (by omega) (by omega) (by omega), hs2Env 5 (by omega) (by omega), hs1Env,
        he5])
      (by rw [hs3Env 6 (by omega) (by omega) (by omega), hs2Env 6 (by omega) (by omega), hs1Env,
        he6])
      (by rw [hs3Env 7 (by omega) (by omega) (by omega), hs2Env 7 (by omega) (by omega), hs1Env,
        he7])
      hs3E9 hDisj3
      (by rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide),
        hPres1Pers 7 (by decide)]; exact hInv.act_off_zero)
      (fun p hp ↦ by
        rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hs3MemPers 7 (by decide),
          hPres1Pers 7 (by decide), hPres1Pers 7 (by decide)]
        exact hInv.act_off_mono p hp)
      (by rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)])
      (fun idx hi ↦ by
        rw [hs3ArrPers 0 (by decide), hs3MemPers 0 (by decide), hPres1Pers 0 (by decide)]
        rcases hActIdx idx hi with ⟨_, _, _, hv, _⟩; exact hv)
      hfPart1
      (fun idx hi ↦ by
        rw [hs3MemMid 14 (by omega) (by omega), hs3MemMid 16 (by omega) (by omega),
          hs3MemMid 18 (by omega) (by omega), hs3MemMid 20 (by omega) (by omega)]
        exact hs2Flg idx hi)
      (fun i hi ↦ by
        rw [hs3MemMid 15 (by omega) (by omega), hs3MemMid 17 (by omega) (by omega),
          hs3MemMid 19 (by omega) (by omega), hs3MemMid 21 (by omega) (by omega)]
        exact hs2Pre i hi)
      (fun p hp ↦ by
        have h7 : s3.mem (s3.arrEnv 7) p = s2.mem (s2.arrEnv 7) p ∧
            s3.mem (s3.arrEnv 7) (p + 1) = s2.mem (s2.arrEnv 7) (p + 1) := by
          rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hs3MemPers 7 (by decide),
            hPres1Pers 7 (by decide), hPres1Pers 7 (by decide), hs2OffEq, hs2OffEq]
          exact ⟨rfl, rfl⟩
        have hd0 : (2 * p) / 2 = p := by omega
        have hd1 : (2 * p + 1) / 2 = p := by omega
        have hm0 : (2 * p) % 2 = 0 := by omega
        have hm1 : (2 * p + 1) % 2 = 1 := by omega
        dsimp only [actLen, isoLenFn]
        rw [h7.1, h7.2, hd0, hd1, hm0, hm1]
        simp)
      (fun c hc ↦ (hs3Arr2223 c hc).2) hs3Arr2425 hs3E10.symm hs3E11.symm hs3Cons with
    ⟨s4, W4, D4, R4, T4, hE4, hs4Sc, hs4Nx, hs4Env, hs4Arr, hs4Pres, hs4IsoLo, hs4IsoHi,
      hs4ActSc, hs4IsoSc, hs4Slots, hs4OtherSlots, hW4, hD4⟩
  -- Step 5–8: 4 register updates (`copyArrReg 0 26`, `copyArrReg 7 24`, `setReg 3`, `setReg 2`)
  let s5 : PRAMState := s4.setArr 0 (s4.arrEnv 26)
  have hE5 : Eval .crew w (.copyArrReg 0 26) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 26 s4
  let s6 : PRAMState := s5.setArr 7 (s5.arrEnv 24)
  have hE6 : Eval .crew w (.copyArrReg 7 24) s5 s6 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 7 24 s5
  let s7 : PRAMState := s6.setReg 3 (isoPoolEnd + newIsoTotal)
  have hs6E3 : s6.env 3 = isoPoolEnd := by
    change s4.env 3 = isoPoolEnd
    rw [hs4Env 3 (by omega), hs3Env 3 (by omega) (by omega) (by omega),
      hs2Env 3 (by omega) (by omega), hs1Env, he3]
  have hs6E11 : s6.env 11 = newIsoTotal := by
    change s4.env 11 = newIsoTotal
    rw [hs4Env 11 (by omega)]
  have hE7 : Eval .crew w (.setReg 3 (.add (.reg 3) (.reg 11))) s6 s7 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs6E3]; omega))
        (WExpr.fits_reg (by rw [hs6E11]; omega)) (by simp [hs6E3, hs6E11]; omega))
      (by simp [hs6E3, hs6E11]) (by funext q; rfl)
  let s8 : PRAMState := s7.setReg 2 (2 * P)
  have hs7E9 : s7.env 9 = 2 * P := by
    change (Function.update s4.env 3 (isoPoolEnd + newIsoTotal)) 9 = 2 * P
    rw [Function.update_of_ne (by omega), hs4Env 9 (by omega), hs3E9]
  have hE8 : Eval .crew w (.setReg 2 (.reg 9)) s7 s8 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by rw [hs7E9]; omega))
      (by simp [hs7E9]) (by funext q; rfl)
  -- Memory transfer facts for `s8.mem = s4.mem`
  have hs8MemEq : s8.mem = s4.mem := rfl
  have hs4Mem1 : ∀ reg ∈ [1, 2, 3, 4, 5, 6, 10], ∀ k,
      s4.mem (s.arrEnv reg) k = s1.mem (s.arrEnv reg) k := fun reg hreg k ↦ by
    have hPers : reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hNe26 : s.arrEnv reg ≠ s3.arrEnv 26 := by
      rw [← hs3ArrPers reg hPers]
      exact (AllocUnder.ne_of_not
        (hs3ArrPers reg hPers ▸ hs2ArrPers reg hPers ▸ hFresh2Pers reg hPers)
        (hs3FreshNew 26 (by omega) (by omega)).1)
    have hNe11 : s.arrEnv reg ≠ s3.arrEnv 11 := by
      rw [hs3ArrPers 11 (by decide)]
      exact hDisj reg hPers 11 (by decide) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    have hNe12 : s.arrEnv reg ≠ s3.arrEnv 12 := by
      rw [hs3ArrPers 12 (by decide)]
      exact hDisj reg hPers 12 (by decide) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    have hNe13 : s.arrEnv reg ≠ s3.arrEnv 13 := by
      rw [hs3ArrPers 13 (by decide)]
      exact hDisj reg hPers 13 (by decide) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    exact (hs4Pres _ k hNe26 hNe11 hNe12 hNe13).trans (hs3MemPers reg hPers k)
  have hs4ActOff : ∀ c ≤ 2 * P, s4.mem (s3.arrEnv 24) c = ∑ i ∈ Finset.range c, actLen i :=
    fun c hc ↦
      (hs4Pres _ c (hs3DisjNew 24 (by omega) (by omega) 26 (by omega) (by omega) (by omega))
        (hDisj3 11 (by decide) 24 (by decide) (by omega)).symm
        (hDisj3 12 (by decide) 24 (by decide) (by omega)).symm
        (hDisj3 13 (by decide) 24 (by decide) (by omega)).symm).trans (hs3Arr2425 c hc).1
  have hs8Arr0 : s8.arrEnv 0 = s3.arrEnv 26 := by
    simp [s8, s7, s6, s5, hs4Arr]
  have hs8Arr7 : s8.arrEnv 7 = s3.arrEnv 24 := by
    simp [s8, s7, s6, s5, hs4Arr]
  have hs8ArrOther : ∀ r ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13], s8.arrEnv r = s.arrEnv r :=
    fun r hr ↦ by
      have hne0 : r ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hne7 : r ≠ 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      change Function.update (Function.update (s4.arrEnv) 0 (s4.arrEnv 26)) 7 _ r = s.arrEnv r
      rw [Function.update_of_ne hne7, Function.update_of_ne hne0, hs4Arr]
      exact hs3ArrPers r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  -- Helper: evaluate `f ws wa idx` in terms of `s1.mem` and `s.mem (s.arrEnv 0) idx`
  have hfChar : ∀ idx < N_act, ∀ ws wa : ℕ,
      f ws wa idx = 1 ↔
        s1.mem (s.arrEnv 6) (s.mem (s.arrEnv 0) idx) = ws ∧
        (if s1.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) <
            s1.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) then 1 else 0) = wa :=
    fun idx _ ws wa ↦ by
      dsimp only [f]
      rw [hs1Arr, hPres1Pers 0 (by decide)]
      by_cases h : s1.mem (s.arrEnv 6) (s.mem (s.arrEnv 0) idx) = ws ∧
          (if s1.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) <
              s1.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) then 1 else 0) = wa
      · simp [h]
      · simp [h]
  -- Prove `LevelPartitionInv` at `j + 1`
  have hInv' : LevelPartitionInv G w s8.mem (s8.arrEnv 10) (s8.arrEnv 1) (s8.arrEnv 2)
      (s8.arrEnv 3) (s8.arrEnv 7) (s8.arrEnv 0) (2 ^ (j + 1)) partOf' := by
    rw [hs8MemEq, hs8ArrOther 10 (by decide), hs8ArrOther 1 (by decide),
      hs8ArrOther 2 (by decide), hs8ArrOther 3 (by decide), hs8Arr7, hs8Arr0]
    have hM10 : ∀ k, s4.mem (s.arrEnv 10) k = s1.mem (s.arrEnv 10) k := hs4Mem1 10 (by decide)
    have hM1 : ∀ k, s4.mem (s.arrEnv 1) k = s1.mem (s.arrEnv 1) k := hs4Mem1 1 (by decide)
    have hM2 : ∀ k, s4.mem (s.arrEnv 2) k = s1.mem (s.arrEnv 2) k := hs4Mem1 2 (by decide)
    have hM3 : ∀ k, s4.mem (s.arrEnv 3) k = s1.mem (s.arrEnv 3) k := hs4Mem1 3 (by decide)
    -- Helper: every `k` in child `c`'s active range comes from a unique `idx` in parent `c / 2`
    have hActFrom : ∀ (c : Fin (2 ^ (j + 1))) (k : ℕ),
        s4.mem (s3.arrEnv 24) c.1 ≤ k → k < s4.mem (s3.arrEnv 24) (c.1 + 1) →
        ∃ idx, s.mem (s.arrEnv 7) (c.1 / 2) ≤ idx ∧ idx < s.mem (s.arrEnv 7) (c.1 / 2 + 1) ∧
          f (c.1 % 2) 1 idx = 1 ∧
          s4.mem (s3.arrEnv 24) c.1 +
            ((∑ i ∈ Finset.range idx, f (c.1 % 2) 1 i) -
              ∑ i ∈ Finset.range (s.mem (s.arrEnv 7) (c.1 / 2)), f (c.1 % 2) 1 i) = k ∧
          s4.mem (s3.arrEnv 26) k = s.mem (s.arrEnv 0) idx := by
      intro c k hk1 hk2
      have hc2P : c.1 < 2 * P := by omega
      have hpP : c.1 / 2 < P := by omega
      rw [hs4ActOff c.1 (by omega)] at hk1
      rw [hs4ActOff (c.1 + 1) (by omega)] at hk2
      have hSc := hs4ActSc (c.1 / 2) hpP
      have h7a : s3.mem (s3.arrEnv 7) (c.1 / 2) = s.mem (s.arrEnv 7) (c.1 / 2) := by
        rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)]
      have h7b : s3.mem (s3.arrEnv 7) (c.1 / 2 + 1) = s.mem (s.arrEnv 7) (c.1 / 2 + 1) := by
        rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)]
      have h0eq : ∀ idx, s3.mem (s3.arrEnv 0) idx = s.mem (s.arrEnv 0) idx := fun idx ↦ by
        rw [hs3ArrPers 0 (by decide), hs3MemPers 0 (by decide), hPres1Pers 0 (by decide)]
      rw [h7a, h7b] at hSc
      by_cases hEv : c.1 % 2 = 0
      · have hcEq : c.1 = 2 * (c.1 / 2) := by omega
        have hc1Eq : c.1 + 1 = 2 * (c.1 / 2) + 1 := by omega
        rw [hcEq] at hk1; rw [hc1Eq] at hk2
        rcases hSc.2.2.1 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
        rw [hs4ActOff c.1 (by omega), hEv, hcEq]
        exact ⟨idx, by simpa [Nat.mul_div_right _ (show 0 < 2 by omega)] using a1,
          by simpa [Nat.mul_div_right _ (show 0 < 2 by omega)] using a2, a3,
          by simpa [Nat.mul_div_right _ (show 0 < 2 by omega)] using a4, a5.trans (h0eq idx)⟩
      · have hMod : c.1 % 2 = 1 := by omega
        have hcEq : c.1 = 2 * (c.1 / 2) + 1 := by omega
        have hc1Eq : c.1 + 1 = 2 * (c.1 / 2) + 2 := by omega
        rw [hcEq] at hk1; rw [hc1Eq] at hk2
        rcases hSc.2.2.2 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
        rw [hs4ActOff c.1 (by omega), hMod, hcEq]
        have hDiv : (2 * (c.1 / 2) + 1) / 2 = c.1 / 2 := by omega
        exact ⟨idx, by simpa [hDiv] using a1, by simpa [hDiv] using a2, a3,
          by simpa [hDiv] using a4, a5.trans (h0eq idx)⟩
    refine ⟨
      ⟨by rw [hM10]; exact hOrd1.csr.off_zero,
       fun v ↦ by rw [hM10, hM10]; exact hOrd1.csr.off_succ v,
       by rw [hM10]; exact hOrd1.csr.total_lt, hOrd1.csr.n_lt,
       fun v j h1 h2 ↦ by rw [hM10] at h1 h2; rw [hM1]; exact hOrd1.csr.adj_mem v j h1 h2,
       fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ by
         rw [hM10] at h1 h2 h3 h4; rw [hM1, hM1] at hEq
         exact hOrd1.csr.adj_nodup v j₁ j₂ h1 h2 h3 h4 hEq⟩,
      fun v ↦ by rw [hM10, hM10, hM2, hM3]; exact hOrd1.del_bounds v,
      fun v j h1 h2 ↦ by
        rw [hM10] at h1; rw [hM2] at h2; rw [hM1]
        rcases hOrd1.left_ordered v j h1 h2 with ⟨hu, hlt⟩
        exact ⟨hu, Fin.lt_def.mpr hlt⟩,
      fun v j h1 h2 ↦ by
        rw [hM2] at h1; rw [hM3] at h2; rw [hM1]
        rcases hOrd1.internal_ordered v j h1 h2 with ⟨hu, hEq⟩
        exact ⟨hu, Fin.ext (by
          change (partOfBis ⟨s1.mem (s.arrEnv 1) j, hu⟩).1 = (partOfBis v).1
          exact congrArg Fin.val hEq)⟩,
      fun v j h1 h2 ↦ by
        rw [hM3] at h1; rw [hM10] at h2; rw [hM1]
        rcases hOrd1.right_ordered v j h1 h2 with ⟨hu, hlt⟩
        exact ⟨hu, Fin.lt_def.mpr hlt⟩,
      by rw [hs4ActOff 0 (by omega)]; simp,
      fun c hc ↦ by
        rw [hs4ActOff c (by omega), hs4ActOff (c + 1) (by omega)]
        exact prefixSum_mono (by omega),
      by rw [← h2P_eq, hs4ActOff (2 * P) (le_refl _), ← hs3E10]; omega,
      fun c i₁ i₂ h1 h2 h3 h4 hEq ↦ by
        rcases hActFrom c i₁ h1 h2 with ⟨idx₁, a1, a2, _, a4, a5⟩
        rcases hActFrom c i₂ h3 h4 with ⟨idx₂, b1, b2, _, b4, b5⟩
        have hIdxEq := hInv.act_nodup ⟨c.1 / 2, by omega⟩ idx₁ idx₂ a1 a2 b1 b2
          (a5.symm.trans (hEq.trans b5))
        subst hIdxEq; exact a4.symm.trans b4,
      fun c v ↦ by
        constructor
        · rintro ⟨k, hk1, hk2, hkv⟩
          rcases hActFrom c k hk1 hk2 with ⟨idx, a1, a2, hF, _, hEq⟩
          have hIdxLt : idx < N_act :=
            lt_of_lt_of_le a2 (hInv.act_off_mono_le (by omega) (le_refl P))
          have hvEq : s.mem (s.arrEnv 0) idx = v.1 := hEq.symm.trans hkv
          have hOldMem := (hInv.act_mem ⟨c.1 / 2, by omega⟩ v).mp ⟨idx, a1, a2, hvEq⟩
          rcases (hfChar idx hIdxLt (c.1 % 2) 1).mp hF with ⟨hSideV, hActV⟩
          rw [hvEq] at hSideV hActV
          have hAct1 : s1.mem (s.arrEnv 2) v.1 < s1.mem (s.arrEnv 3) v.1 := by
            by_contra hNo; simp [hNo] at hActV
          have hPv := (hActSide v hOldMem.2).2
          have hOldVal : (partOf v).1 = c.1 / 2 := congrArg Fin.val hOldMem.1
          rw [hOldVal, hSideV] at hPv
          exact ⟨Fin.ext (by change (partOfBis v).1 = c.1; omega), by rw [hM2, hM3]; exact hAct1⟩
        · rintro ⟨hPv, hActV⟩
          rw [hM2, hM3] at hActV
          have hOldAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by
            have hdb := hInv.del_bounds v
            by_contra hNo
            have hEq : s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 := by omega
            have hSt := (hIsoStay v hEq).2; omega
          have hOldP : partOf v = ⟨c.1 / 2, by omega⟩ := Fin.ext (by
            have hdVal := hPartDivBis v
            have hVal : (partOfBis v).1 = c.1 := congrArg Fin.val hPv
            change (partOf v).1 = c.1 / 2; omega)
          rcases (hInv.act_mem ⟨c.1 / 2, by omega⟩ v).mpr ⟨hOldP, hOldAct⟩ with ⟨idx, a1, a2, hvEq⟩
          dsimp only at a1 a2
          have hIdxLt : idx < N_act :=
            lt_of_lt_of_le a2 (hInv.act_off_mono_le (by omega) (le_refl P))
          have hSideV : s1.mem (s.arrEnv 6) v.1 = c.1 % 2 := by
            have hS := (hActSide v hOldAct).1
            have hVal : (partOfBis v).1 = c.1 := congrArg Fin.val hPv
            omega
          have hF : f (c.1 % 2) 1 idx = 1 :=
            (hfChar idx hIdxLt (c.1 % 2) 1).mpr ⟨hvEq.symm ▸ hSideV, by simp [hvEq, hActV]⟩
          have hSc := hs4ActSc (c.1 / 2) (by omega)
          have h7a : s3.mem (s3.arrEnv 7) (c.1 / 2) = s.mem (s.arrEnv 7) (c.1 / 2) := by
            rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)]
          have h7b : s3.mem (s3.arrEnv 7) (c.1 / 2 + 1) = s.mem (s.arrEnv 7) (c.1 / 2 + 1) := by
            rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)]
          have h0eq : s3.mem (s3.arrEnv 0) idx = v.1 := by
            rw [hs3ArrPers 0 (by decide), hs3MemPers 0 (by decide), hPres1Pers 0 (by decide), hvEq]
          rw [h7a, h7b] at hSc
          have hMo := prefixSum_mono (f := f (c.1 % 2) 1) a1
          have hLt := prefixSum_lt_of_one (f := f (c.1 % 2) 1) a2 hF
          set k := (∑ i ∈ Finset.range c.1, actLen i) +
            ((∑ i ∈ Finset.range idx, f (c.1 % 2) 1 i) -
              ∑ i ∈ Finset.range (s.mem (s.arrEnv 7) (c.1 / 2)), f (c.1 % 2) 1 i)
          have hLenC : actLen c.1 =
              (∑ i ∈ Finset.range (s.mem (s.arrEnv 7) (c.1 / 2 + 1)), f (c.1 % 2) 1 i) -
              ∑ i ∈ Finset.range (s.mem (s.arrEnv 7) (c.1 / 2)), f (c.1 % 2) 1 i := by
            dsimp only [actLen]; rw [hs2OffEq, hs2OffEq]
            by_cases hEv : c.1 % 2 = 0
            · simp [hEv]
            · have hMod : c.1 % 2 = 1 := by omega
              simp [hMod]
          refine ⟨k, ?_, ?_, ?_⟩
          · rw [hs4ActOff c.1 (by omega)]; dsimp only [k]; omega
          · rw [hs4ActOff (c.1 + 1) (by omega), Finset.sum_range_succ, hLenC]
            dsimp only [k]; omega
          · by_cases hEv : c.1 % 2 = 0
            · have hcEq : c.1 = 2 * (c.1 / 2) := by omega
              dsimp only [k]; rw [hEv, hcEq]
              have hDiv : (2 * (c.1 / 2)) / 2 = c.1 / 2 := by omega
              rw [hDiv]
              exact (hSc.1 idx a1 a2 (hEv ▸ hF)).trans h0eq
            · have hMod : c.1 % 2 = 1 := by omega
              have hcEq : c.1 = 2 * (c.1 / 2) + 1 := by omega
              dsimp only [k]; rw [hMod, hcEq]
              have hDiv : (2 * (c.1 / 2) + 1) / 2 = c.1 / 2 := by omega
              rw [hDiv]
              exact (hSc.2.1 idx a1 a2 (by simpa [hMod] using hF)).trans h0eq,
      fun c k hk1 hk2 ↦ by
        rcases hActFrom c k hk1 hk2 with ⟨idx, a1, a2, _, _, hEq⟩
        rw [hEq]; exact hInv.act_lt ⟨c.1 / 2, by omega⟩ idx a1 a2⟩
  -- Prove `IsoPoolInv` at `j + 1` via `aggLevelStep_isoPoolInv`
  have hIso' : IsoPoolInv s8.mem (s8.arrEnv 2) (s8.arrEnv 3) (s8.arrEnv 11) (s8.arrEnv 12)
      (s8.arrEnv 13) t (j + 1) (isoPoolEnd + newIsoTotal) partOf' := by
    rw [hs8MemEq, hs8ArrOther 2 (by decide), hs8ArrOther 3 (by decide),
      hs8ArrOther 11 (by decide), hs8ArrOther 12 (by decide), hs8ArrOther 13 (by decide)]
    exact aggLevelStep_isoPoolInv hjt hInv hIso hOrd1 hPartDivBis hIsoStay hActSide
      (hs4Mem1 2 (by decide)) (hs4Mem1 3 (by decide)) hfChar
      (fun c _ ↦ by
        dsimp only [isoLenFn]; rw [hs2OffEq, hs2OffEq]
        by_cases hEv : c % 2 = 0
        · simp [hEv]
        · have hMod : c % 2 = 1 := by omega
          simp [hMod])
      hs3E11
      (fun k hk ↦ by
        have h11 := hs4IsoLo k hk
        rw [hs3ArrPers 11 (by decide), hs3MemPers 11 (by decide),
          hPres1Pers 11 (by decide)] at h11
        exact h11)
      (fun p hp ↦ by
        have hSc := hs4IsoSc p hp
        have h7a : s3.mem (s3.arrEnv 7) p = s.mem (s.arrEnv 7) p := by
          rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)]
        have h7b : s3.mem (s3.arrEnv 7) (p + 1) = s.mem (s.arrEnv 7) (p + 1) := by
          rw [hs3ArrPers 7 (by decide), hs3MemPers 7 (by decide), hPres1Pers 7 (by decide)]
        have h0eq : ∀ idx, s3.mem (s3.arrEnv 0) idx = s.mem (s.arrEnv 0) idx := fun idx ↦ by
          rw [hs3ArrPers 0 (by decide), hs3MemPers 0 (by decide), hPres1Pers 0 (by decide)]
        rw [h7a, h7b, hs3ArrPers 11 (by decide)] at hSc
        refine ⟨fun idx a1 a2 a3 ↦ (hSc.1 idx a1 a2 a3).trans (h0eq idx),
          fun idx a1 a2 a3 ↦ (hSc.2.1 idx a1 a2 a3).trans (h0eq idx),
          fun k a1 a2 ↦ ?_, fun k a1 a2 ↦ ?_⟩
        · rcases hSc.2.2.1 k a1 a2 with ⟨idx, b1, b2, b3, b4, b5⟩
          exact ⟨idx, b1, b2, b3, b4, b5.trans (h0eq idx)⟩
        · rcases hSc.2.2.2 k a1 a2 with ⟨idx, b1, b2, b3, b4, b5⟩
          exact ⟨idx, b1, b2, b3, b4, b5.trans (h0eq idx)⟩)
      (fun c hc ↦ by
        have hSl := hs4Slots c hc
        rw [hs3ArrPers 12 (by decide), hs3ArrPers 13 (by decide)] at hSl
        exact hSl)
      (fun idx hNot ↦ by
        have hO := hs4OtherSlots idx hNot
        rw [hs3ArrPers 12 (by decide), hs3ArrPers 13 (by decide),
          hs3MemPers 12 (by decide), hs3MemPers 13 (by decide),
          hPres1Pers 12 (by decide), hPres1Pers 13 (by decide)] at hO
        exact hO)
  -- Edge decay transported from `Fin (2 * P)` to `Fin (2 ^ (j + 1))`
  have hDecay' : 6 * (∑ c : Fin (2 ^ (j + 1)), inducedEdgeCount G (partSet partOf' c)) ≤ 5 * M := by
    have hEqSum : ∑ c : Fin (2 ^ (j + 1)), inducedEdgeCount G (partSet partOf' c) =
        ∑ c : Fin (2 * P), inducedEdgeCount G (partSet partOfBis c) := by
      refine Finset.sum_bij (fun c _ ↦ (⟨c.1, by rw [h2P_eq]; exact c.2⟩ : Fin (2 * P)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ ↦ ⟨⟨b.1, by rw [← h2P_eq]; exact b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun c _ ↦ by congr 1; ext v; simp [mem_partSet, Fin.ext_iff, partOf'])
    rw [hEqSum]; exact hDecayBis
  -- Freshness & disjointness of persistent registers at `s8`
  have hs8Sc : s8.scope = s.scope := by
    change s4.scope = s.scope; rw [hs4Sc, hs3Sc, hs2Sc, hs1Sc]
  have hs3Sc0 : s3.scope = s.scope := hs3Sc.trans (hs2Sc.trans hs1Sc)
  have hs8Nx : s8.nextArr = s3.nextArr + 1 := hs4Nx
  have hs3Gt0 : s.nextArr < s3.nextArr :=
    lt_trans (lt_trans (by rw [hs1Nx]; omega) hs2Nx) hs3Nx
  have hFresh8 : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder s8.scope s8.nextArr (s8.arrEnv reg) := fun reg hreg hA ↦ by
    rw [hs8Sc, hs8Nx] at hA
    by_cases h0 : reg = 0
    · subst h0; rw [hs8Arr0] at hA
      exact (hs3FreshNew 26 (by omega) (by omega)).2
        (hs3Sc0.symm ▸ AllocUnder.mono (by omega) hA)
    · by_cases h7 : reg = 7
      · subst h7; rw [hs8Arr7] at hA
        exact (hs3FreshNew 24 (by omega) (by omega)).2
          (hs3Sc0.symm ▸ AllocUnder.mono (by omega) hA)
      · have hO : reg ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl h0
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact absurd rfl h7
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
        rw [hs8ArrOther reg hO] at hA
        exact hFresh reg hreg (AllocUnder.mono (by omega) hA)
  have hDisj8 : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], a ≠ b → s8.arrEnv a ≠ s8.arrEnv b := by
    intro a ha b hb hab
    have hNewSep : ∀ (rNew rOld : ℕ), rNew ∈ [24, 26] →
        rOld ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13] → s3.arrEnv rNew ≠ s.arrEnv rOld := by
      intro rNew rOld hN hO
      have hOld12 : rOld ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hO ⊢
        rcases hO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hAu : AllocUnder s.scope s.nextArr (s3.arrEnv rNew) := by
        have hAu2 : AllocUnder s2.scope s2.nextArr (s3.arrEnv rNew) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
          rcases hN with rfl | rfl
          · exact (hs3FreshNew 24 (by omega) (by omega)).1
          · exact (hs3FreshNew 26 (by omega) (by omega)).1
        exact AllocUnder.mono (by rw [hs1Nx]; omega)
          (hs1Sc ▸ AllocUnder.mono (le_of_lt hs2Nx) (hs2Sc ▸ hAu2))
      exact (AllocUnder.ne_of_not (hFresh rOld hOld12) hAu).symm
    by_cases ha07 : a = 0 ∨ a = 7 <;> by_cases hb07 : b = 0 ∨ b = 7
    · rcases ha07 with rfl | rfl <;> rcases hb07 with rfl | rfl
      · exact absurd rfl hab
      · rw [hs8Arr0,
        hs8Arr7]; exact hs3DisjNew 26 (by omega) (by omega) 24 (by omega) (by omega) (by omega)
      · rw [hs8Arr7,
        hs8Arr0]; exact hs3DisjNew 24 (by omega) (by omega) 26 (by omega) (by omega) (by omega)
      · exact absurd rfl hab
    · have hbO : b ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hb07
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd (Or.inr rfl) hb07
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      rw [hs8ArrOther b hbO]
      rcases ha07 with rfl | rfl
      · rw [hs8Arr0]; exact hNewSep 26 b (by decide) hbO
      · rw [hs8Arr7]; exact hNewSep 24 b (by decide) hbO
    · have haO : a ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) ha07
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd (Or.inr rfl) ha07
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      rw [hs8ArrOther a haO]
      rcases hb07 with rfl | rfl
      · rw [hs8Arr0]; exact (hNewSep 26 a (by decide) haO).symm
      · rw [hs8Arr7]; exact (hNewSep 24 a (by decide) haO).symm
    · have haO : a ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) ha07
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd (Or.inr rfl) ha07
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      have hbO : b ∈ [1, 2, 3, 4, 5, 6, 10, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hb07
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd (Or.inr rfl) hb07
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      rw [hs8ArrOther a haO, hs8ArrOther b hbO]; exact hDisj a ha b hb hab
  -- Depth bounds
  have hClogN : Nat.clog 2 N_act ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (by omega)
  have hClog2P : Nat.clog 2 (2 * P) ≤ j + 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (by rw [h2P_eq])
  have hLogMul : Nat.clog 2 (n + 1) + 1 ≤
      (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hLogPos : 1 ≤ (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨s8, _, _, _, _, partOf', isoPoolEnd + newIsoTotal,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4
      (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7 hE8)))))),
    hs8Sc, by rw [hs8Nx]; omega,
    by simp [s8, h2P_eq],
    by simp [s8, s7],
    by
      simp only [s8, s7, s6, s5, PRAMState.setReg_env, PRAMState.setArr_env,
          PRAMState.setArr_arrEnv]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hs4Env 4 (by omega), hs3Env 4 (by omega) (by omega) (by omega),
        hs2Env 4 (by omega) (by omega), hs1Env, he4],
    by
      simp only [s8, s7, s6, s5, PRAMState.setReg_env, PRAMState.setArr_env,
          PRAMState.setArr_arrEnv]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hs4Env 5 (by omega), hs3Env 5 (by omega) (by omega) (by omega),
        hs2Env 5 (by omega) (by omega), hs1Env, he5],
    by
      simp only [s8, s7, s6, s5, PRAMState.setReg_env, PRAMState.setArr_env,
          PRAMState.setArr_arrEnv]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hs4Env 6 (by omega), hs3Env 6 (by omega) (by omega) (by omega),
        hs2Env 6 (by omega) (by omega), hs1Env, he6],
    by
      simp only [s8, s7, s6, s5, PRAMState.setReg_env, PRAMState.setArr_env,
          PRAMState.setArr_arrEnv]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hs4Env 7 (by omega), hs3Env 7 (by omega) (by omega) (by omega),
        hs2Env 7 (by omega) (by omega), hs1Env, he7],
    hs8ArrOther,
    by
      rw [hs8Arr0]
      exact AllocUnder.mono (by rw [hs1Nx]; omega)
        (hs1Sc ▸ AllocUnder.mono (le_of_lt hs2Nx)
          (hs2Sc ▸ (hs3FreshNew 26 (by omega) (by omega)).1)),
    by
      rw [hs8Arr7]
      exact AllocUnder.mono (by rw [hs1Nx]; omega)
        (hs1Sc ▸ AllocUnder.mono (le_of_lt hs2Nx)
          (hs2Sc ▸ (hs3FreshNew 24 (by omega) (by omega)).1)),
    hDisj8, hFresh8,
    fun aid k hNA hNe ↦ by
      change s4.mem aid k = s.mem aid k
      have hNA1 : ¬ AllocUnder s1.scope s1.nextArr aid := fun hA ↦
        hNA (AllocUnder.mono (by rw [hs1Nx]; omega) (hs1Sc ▸ hA))
      have hNA2 : ¬ AllocUnder s2.scope s2.nextArr aid := fun hA ↦
        hNA1 (AllocUnder.mono (le_of_lt hs2Nx) (hs2Sc ▸ hA))
      have hNe26 : aid ≠ s3.arrEnv 26 :=
        AllocUnder.ne_of_not hNA2 (hs3FreshNew 26 (by omega) (by omega)).1
      exact (hs4Pres aid k hNe26
        (hs3ArrPers 11 (by decide) ▸ hNe 11 (by decide))
        (hs3ArrPers 12 (by decide) ▸ hNe 12 (by decide))
        (hs3ArrPers 13 (by decide) ▸ hNe 13 (by decide))).trans
        ((hs3Pres aid k hNA2).trans ((hs2Pres aid k hNA1).trans
          (hs1Pres aid k hNA (hNe 1 (by decide)) (hNe 2 (by decide)) (hNe 3 (by decide))
            (hNe 4 (by decide)) (hNe 5 (by decide)) (hNe 6 (by decide))))),
    hInv', hIso', hDecay',
    by
      have hW1' : W1 ≤ 1160000 * (M + 2 ^ j + 1) := hW1
      omega, by
      have hMul : 14100 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) =
          14100 * ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) := Nat.mul_assoc _ _ _
      have hMul2 : 16000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) =
          16000 * ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) := Nat.mul_assoc _ _ _
      change D1 + (D2 + (D3 + (D4 + (1 + (1 + (3 + 1)))))) ≤
        16000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) + 400 * (j + 2)
      rw [hMul] at hD1; rw [hMul2]; omega⟩

end Papers.arxiv_2608_08296
