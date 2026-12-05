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

public import Papers.arxiv_2608_08296.AggregateLevel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Aggregate Sparsification Isolated-List Flattening Pass

This module implements `aggFlattenIsoProg` and proves `eval_aggFlattenIsoProg`, flattening the
level-`t` isolated-vertex slot pool `(isoPool, isoStart, isoLen)` into contiguous per-part
arrays `(isoOff, isoData)` for `OrderedSparsePartition` (`cor:aggregate-sparsification`).

## Main definitions

- `aggFlattenIsoProg`: CREW PRAM program flattening the level-`t` isolated pool into
  `(arr 15 = isoOff, arr 16 = isoData)`.

## Main results

- `eval_aggFlattenIsoProg`: exact isolated-list specification in `O(2^t * (t + 1) + n + 1)` work
  and `O(t + 1)` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Final Isolated-List Flattening Pass (`aggFlattenIsoProg`) -/

/-- Flattens the level-`t` isolated-vertex pool `(isoPool, isoStart, isoLen)` into contiguous
per-part arrays `(arr 15 = isoOff, arr 16 = isoData)` on a CREW PRAM. -/
def aggFlattenIsoProg : PRAMProg :=
  .seq (.setReg 8 (.mul (.reg 7) (.reg 6))) <|
  .seq (.call [.reg 8] [13] [9] [14] prefixSumProg) <|
  .seq (.allocFill 15 15 (.add (.reg 7) (.const 1)) (.load 14 (.mul (.reg 15) (.reg 6)))) <|
  .seq (.allocFill 16 15 (.reg 9) (.const 0)) <|
  .parFor 13 (.reg 8)
    (.parWrite 15 (.load 13 (.reg 13)) (.const 1) 16
      (.add (.load 14 (.reg 13)) (.reg 15))
      (.load 11 (.add (.load 12 (.reg 13)) (.reg 15))))

/-- Exact specification of `aggFlattenIsoProg`: produces fresh `(arr 15 = isoOff, arr 16 = isoData)`
satisfying all isolated-list fields of `OrderedSparsePartition` at level `j = t` in
`O(2^t * (t + 1) + n + 1)` work and `O(t + 1)` depth on a CREW PRAM. -/
theorem eval_aggFlattenIsoProg {w n t isoPoolEnd : ℕ} {partOf : Fin n → Fin (2 ^ t)}
    {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 32 * (n + 2 ^ t * (t + 1) + 2) < 2 ^ w)
    (he6 : s.env 6 = t + 1) (he7 : s.env 7 = 2 ^ t)
    (hFresh : ∀ reg ∈ [11, 12, 13], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hIso : IsoPoolInv s.mem (s.arrEnv 2) (s.arrEnv 3) (s.arrEnv 11) (s.arrEnv 12) (s.arrEnv 13)
      t t isoPoolEnd partOf) :
    let P := 2 ^ t
    ∃ s' W D R T,
      Eval .crew w aggFlattenIsoProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      (∀ r, r ≠ 8 → r ≠ 9 → s'.env r = s.env r) ∧
      (∀ r, r ≠ 14 → r ≠ 15 → r ≠ 16 → s'.arrEnv r = s.arrEnv r) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 15) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 16) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 15) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 16) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ p < P, s'.mem (s'.arrEnv 15) p ≤ s'.mem (s'.arrEnv 15) (p + 1)) ∧
      s'.mem (s'.arrEnv 15) P ≤ n ∧
      (∀ (p : Fin P) (i₁ i₂ : ℕ),
        s'.mem (s'.arrEnv 15) p.1 ≤ i₁ → i₁ < s'.mem (s'.arrEnv 15) (p.1 + 1) →
        s'.mem (s'.arrEnv 15) p.1 ≤ i₂ → i₂ < s'.mem (s'.arrEnv 15) (p.1 + 1) →
        s'.mem (s'.arrEnv 16) i₁ = s'.mem (s'.arrEnv 16) i₂ → i₁ = i₂) ∧
      (∀ (p : Fin P) (v : Fin n),
        (∃ i, s'.mem (s'.arrEnv 15) p.1 ≤ i ∧ i < s'.mem (s'.arrEnv 15) (p.1 + 1) ∧
          s'.mem (s'.arrEnv 16) i = v.1) ↔
        (partOf v = p ∧ s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1)) ∧
      (∀ (p : Fin P) (i : ℕ),
        s'.mem (s'.arrEnv 15) p.1 ≤ i → i < s'.mem (s'.arrEnv 15) (p.1 + 1) →
        s'.mem (s'.arrEnv 16) i < n) ∧
      W ≤ 500 * (2 ^ t * (t + 1) + n + 1) ∧ D ≤ 400 * (t + 2) := by
  intro P
  set slots := P * (t + 1)
  have h2tLe : P ≤ slots := Nat.le_mul_of_pos_right _ (by omega)
  have ht1Le : t + 1 ≤ slots := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  -- Total length of all slots is `≤ isoPoolEnd ≤ n` by pairwise disjointness in `[0, isoPoolEnd)`
  let slotLen : ℕ → ℕ := fun idx ↦ s.mem (s.arrEnv 13) idx
  let slotIco : ℕ → Finset ℕ := fun idx ↦
    Finset.Ico (s.mem (s.arrEnv 12) idx) (s.mem (s.arrEnv 12) idx + slotLen idx)
  have hFlatLeEnd : ∑ idx ∈ Finset.range slots, slotLen idx ≤ isoPoolEnd := by
    have hPairDisj : (Finset.range slots : Set ℕ).PairwiseDisjoint slotIco := by
      intro idx₁ h1 idx₂ h2 hne
      rw [Finset.mem_coe, Finset.mem_range] at h1 h2
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1 hx2
      have hq1 : idx₁ / (t + 1) < P := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
      have hq2 : idx₂ / (t + 1) < P := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
      have hℓ1 : idx₁ % (t + 1) ≤ t := by have := Nat.mod_lt idx₁ (show 0 < t + 1 by omega); omega
      have hℓ2 : idx₂ % (t + 1) ≤ t := by have := Nat.mod_lt idx₂ (show 0 < t + 1 by omega); omega
      have hE1 : idx₁ / (t + 1) * (t + 1) + idx₁ % (t + 1) = idx₁ := by
        rw [mul_comm]; exact Nat.div_add_mod idx₁ (t + 1)
      have hE2 : idx₂ / (t + 1) * (t + 1) + idx₂ % (t + 1) = idx₂ := by
        rw [mul_comm]; exact Nat.div_add_mod idx₂ (t + 1)
      have hOr : idx₁ / (t + 1) ≠ idx₂ / (t + 1) ∨ idx₁ % (t + 1) ≠ idx₂ % (t + 1) := by
        by_contra h; push Not at h; exact hne (by rw [← hE1, ← hE2, h.1, h.2])
      exact hIso.slot_disj _ hq1 _ hℓ1 _ hq2 _ hℓ2 hOr x
        (hE1.symm ▸ hx1.1) (hE1.symm ▸ hx1.2) (hE2.symm ▸ hx2.1) (hE2.symm ▸ hx2.2)
    have hSub : (Finset.range slots).biUnion slotIco ⊆ Finset.range isoPoolEnd := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨idx, hidx, hxI⟩
      rw [Finset.mem_range] at hidx ⊢
      rw [Finset.mem_Ico] at hxI
      have hq : idx / (t + 1) < P := (Nat.div_lt_iff_lt_mul (by omega)).mpr hidx
      have hℓ : idx % (t + 1) ≤ t := by have := Nat.mod_lt idx (show 0 < t + 1 by omega); omega
      have hE : idx / (t + 1) * (t + 1) + idx % (t + 1) = idx := by
        rw [mul_comm]; exact Nat.div_add_mod idx (t + 1)
      have hBnd := hIso.slot_bounds _ hq _ hℓ
      rw [hE] at hBnd; dsimp only [slotLen] at hxI; omega
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_biUnion hPairDisj, Finset.card_range] at hCard
    have hCardEq : ∀ idx ∈ Finset.range slots, (slotIco idx).card = slotLen idx := fun idx _ ↦ by
      simp [slotIco]
    rw [Finset.sum_congr rfl hCardEq] at hCard
    exact hCard
  set flatTotal := ∑ idx ∈ Finset.range slots, slotLen idx
  have hFlatLeN : flatTotal ≤ n := le_trans hFlatLeEnd hIso.end_le
  -- Step 1: `setReg 8 := P * (t + 1)`
  let s1 := s.setReg 8 slots
  have hE1 : Eval .crew w (.setReg 8 (.mul (.reg 7) (.reg 6))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_reg (by rw [he7]; omega)) (WExpr.fits_reg (by rw [he6]; omega))
        (by
          have hSLt : 2 ^ t * (t + 1) < 2 ^ w := by
            have : slots < 2 ^ w := by omega
            exact this
          simpa [he7, he6] using hSLt))
      (by simp [he7, he6, slots, P]) (by funext q; rfl)
  -- Step 2: `prefixSumProg` on `isoLen` (`arr 13`) → `(env 9 = flatTotal, arr 14 = flatOff)`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 8].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([13].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = slots := by simp [sc2, s1]
  have hsc2_a0 : sc2.arrEnv 0 = s.arrEnv 13 := rfl
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0, hsc2_a0]; change flatTotal < 2 ^ w; omega) with
    ⟨sb2, W2, D2, R2, T2, hEb2, _, _, hsb2A0, hTb2, _, hTot2, hPre2, hW2, hD2⟩
  rw [hsc2_0, hsc2_a0] at hTot2 hPre2
  rw [hsc2_0] at hW2 hD2
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 8]) (arrArgs := [13])
    (retRegs := [9]) (retArrs := [14]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [9] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [14] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb2 fun hT ↦
      hNA (AllocUnder.of_child (hTb2 aid j hT))
  have hs2A14 : s2.arrEnv 14 = sb2.arrEnv 0 := by simp [s2, List.range_one]
  have hs2E9 : s2.env 9 = flatTotal := by
    simp [s2, List.range_one, hTot2, sc2, s1, flatTotal, slotLen]
  have hs2E6 : s2.env 6 = t + 1 := by
    simp [s2, s1, List.range_one, he6]
  have hs2E7 : s2.env 7 = P := by simp [s2, s1, List.range_one, he7, P]
  have hs2E8 : s2.env 8 = slots := by simp [s2, s1, List.range_one]
  -- Step 3: `allocFill 15` (`isoOff[p] = flatOff[p * (t + 1)]`)
  let a15 : ArrId := (s.nextArr + 1) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 15) (var := 15)
      (lenExpr := .add (.reg 7) (.const 1)) (initExpr := .load 14 (.mul (.reg 15) (.reg 6)))
      (s := s2)
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs2E7]; omega))
        (WExpr.fits_const (c := 1) (by omega)) (by simp [hs2E7]; omega))
      (fun p hp ↦ by
        have hpP : p ≤ P := by
          have : p < P + 1 := by simpa [hs2E7] using hp
          omega
        have hMulLe : p * (t + 1) ≤ slots := Nat.mul_le_mul_right (t + 1) hpP
        have hSumLe : ∑ i ∈ Finset.range (p * (t + 1)), slotLen i ≤ flatTotal :=
          prefixSum_mono hMulLe
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_mul (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [hs2E6]; omega)) (by simp [hs2E6]; omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (6 : ℕ) ≠ 15), hs2E6, hs2A14]
            change sb2.mem (sb2.arrEnv 0) (p * (t + 1)) < 2 ^ w
            rw [hPre2 _ hMulLe]; change ∑ i ∈ Finset.range (p * (t + 1)), slotLen i < 2 ^ w
            omega)⟩) with ⟨m3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := m3, arrEnv := Function.update s2.arrEnv 15 a15, nextArr := s2.nextArr + 1 }
  have hm3_15 : ∀ p ≤ P, m3 a15 p = ∑ i ∈ Finset.range (p * (t + 1)), slotLen i := fun p hp ↦ by
    have h := hw3 p (by simpa [hs2E7] using Nat.lt_succ_of_le hp)
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 15), hs2E6, hs2A14] at h
    exact h.trans (hPre2 _ (Nat.mul_le_mul_right (t + 1) hp))
  -- Step 4: `allocFill 16` (`isoData` of length `flatTotal`)
  let a16 : ArrId := (s.nextArr + 2) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 16) (var := 15)
      (lenExpr := .reg 9) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3, hs2E9]; omega))
      (fun i hi ↦ by
        have hi' : i < flatTotal := by simpa [s3, hs2E9] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with ⟨m4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := m4, arrEnv := Function.update s3.arrEnv 16 a16, nextArr := s3.nextArr + 1 }
  have hA15Ne16 : a15 ≠ a16 := fun h ↦ by have := congrArg List.head? h; simp [a15, a16] at this
  have hSb2Not1 : ¬ AllocUnder s.scope (s.nextArr + 1) (sb2.arrEnv 0) :=
    not_allocUnder_succ_of_child hsb2A0
  have hSb2Ne15 : sb2.arrEnv 0 ≠ a15 :=
    AllocUnder.ne_of_not hSb2Not1 (AllocUnder.self s.scope (s.nextArr + 1))
  have hSb2Ne16 : sb2.arrEnv 0 ≠ a16 :=
    AllocUnder.ne_of_not hSb2Not1
      (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)))
  have hm4_pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → m4 aid j = s.mem aid j :=
    fun aid j hNA ↦
      (ho4 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)))))).trans
      ((ho3 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans
      (hs2Pres aid j hNA))
  have hm4_14 : ∀ idx ≤ slots, m4 (sb2.arrEnv 0) idx = ∑ i ∈ Finset.range idx, slotLen i :=
    fun idx hidx ↦
      (ho4 _ idx (Or.inl hSb2Ne16)).trans ((ho3 _ idx (Or.inl hSb2Ne15)).trans (hPre2 idx hidx))
  have hm4_15 : ∀ p ≤ P, m4 a15 p = ∑ i ∈ Finset.range (p * (t + 1)), slotLen i := fun p hp ↦
    (ho4 a15 p (Or.inl hA15Ne16)).trans (hm3_15 p hp)
  -- Step 5: `parFor 13 (.reg 8)` copying each slot into `isoData` (`arr 16`)
  let flatOff : ℕ → ℕ := fun idx ↦ ∑ i ∈ Finset.range idx, slotLen i
  let body : PRAMProg :=
    .parWrite 15 (.load 13 (.reg 13)) (.const 1) 16
      (.add (.load 14 (.reg 13)) (.reg 15))
      (.load 11 (.add (.load 12 (.reg 13)) (.reg 15)))
  let Post5 : ℕ → PRAMState → Prop := fun idx st ↦
    idx < slots → ∀ r < slotLen idx,
      st.mem a16 (flatOff idx + r) = s.mem (s.arrEnv 11) (s.mem (s.arrEnv 12) idx + r)
  let Tb5 : ℕ → ArrId × ℕ → Prop := fun idx q ↦
    q.1 = a16 ∧ flatOff idx ≤ q.2 ∧ q.2 < flatOff (idx + 1)
  let Rb5 : ℕ → ArrId × ℕ → Prop := fun _ q ↦
    q.1 = s.arrEnv 11 ∨ q.1 = s.arrEnv 12 ∨ q.1 = s.arrEnv 13 ∨ q.1 = sb2.arrEnv 0
  have hs4A : s4.arrEnv 11 = s.arrEnv 11 ∧ s4.arrEnv 12 = s.arrEnv 12 ∧
      s4.arrEnv 13 = s.arrEnv 13 ∧ s4.arrEnv 14 = sb2.arrEnv 0 ∧ s4.arrEnv 16 = a16 :=
    ⟨by simp [s4, s3, s2, s1, List.range_one],
     by simp [s4, s3, s2, s1, List.range_one],
     by simp [s4, s3, s2, s1, List.range_one],
     by simp [s4, s3, hs2A14], by simp [s4]⟩
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 13) (countExpr := .reg 8)
      (body := body) (s := s4) (WExpr.fits_reg (by simp [s4, s3, hs2E8]; omega))
      Post5 (fun idx ↦ 25 * (slotLen idx + 1)) (fun _ ↦ 25) Rb5 Tb5
      (fun idx hidx ↦ by
        have hLt : idx < slots := by simpa [s4, s3, hs2E8] using hidx
        have hq : idx / (t + 1) < P := (Nat.div_lt_iff_lt_mul (by omega)).mpr hLt
        have hℓ : idx % (t + 1) ≤ t := by have := Nat.mod_lt idx (show 0 < t + 1 by omega); omega
        have hE : idx / (t + 1) * (t + 1) + idx % (t + 1) = idx := by
          rw [mul_comm]; exact Nat.div_add_mod idx (t + 1)
        have hBnd := hIso.slot_bounds _ hq _ hℓ
        rw [hE] at hBnd
        have hEndLe : isoPoolEnd ≤ n := hIso.end_le
        have hOffNext : flatOff idx + slotLen idx = flatOff (idx + 1) :=
          (Finset.sum_range_succ _ _).symm
        have hOffLe : flatOff (idx + 1) ≤ flatTotal := prefixSum_mono (by omega)
        let stIn : PRAMState :=
          { s4 with
            env := Function.update s4.env 13 idx
            scope := idx :: s4.nextArr :: s4.scope
            nextArr := 0 }
        have hM11 : ∀ j, stIn.mem (stIn.arrEnv 11) j = s.mem (s.arrEnv 11) j := fun j ↦ by
          change m4 (s4.arrEnv 11) j = _; rw [hs4A.1]
          exact hm4_pres0 _ j (hFresh 11 (by decide))
        have hM12 : ∀ j, stIn.mem (stIn.arrEnv 12) j = s.mem (s.arrEnv 12) j := fun j ↦ by
          change m4 (s4.arrEnv 12) j = _; rw [hs4A.2.1]
          exact hm4_pres0 _ j (hFresh 12 (by decide))
        have hM13 : ∀ j, stIn.mem (stIn.arrEnv 13) j = s.mem (s.arrEnv 13) j := fun j ↦ by
          change m4 (s4.arrEnv 13) j = _; rw [hs4A.2.2.1]
          exact hm4_pres0 _ j (hFresh 13 (by decide))
        have hM14 : ∀ j ≤ slots, stIn.mem (stIn.arrEnv 14) j = flatOff j := fun j hj ↦ by
          change m4 (s4.arrEnv 14) j = _; rw [hs4A.2.2.2.1]; exact hm4_14 j hj
        rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 16)
            (countExpr := .load 13 (.reg 13)) (condExpr := .const 1)
            (idxExpr := .add (.load 14 (.reg 13)) (.reg 15))
            (valExpr := .load 11 (.add (.load 12 (.reg 13)) (.reg 15))) (s := stIn)
            (WExpr.fits_load (WExpr.fits_reg (by simp [stIn]; omega))
              (by simp only [WExpr.eval_reg, stIn, Function.update_self]; rw [hM13]; omega))
            (fun r hr ↦ by
              have hr' : r < slotLen idx := by
                have hEv : (WExpr.load 13 (.reg 13)).eval w stIn.mem stIn.arrEnv stIn.env =
                    slotLen idx := by
                  simp only [WExpr.eval_reg, WExpr.eval_load, stIn,
                      Function.update_self]; exact hM13 idx
                rwa [hEv] at hr
              have hE13 : Function.update stIn.env 15 r 13 = idx := by simp [stIn]
              have hLoad14 : (WExpr.load 14 (.reg 13)).Fits w stIn.mem stIn.arrEnv
                  (Function.update stIn.env 15 r) :=
                WExpr.fits_load (a := 14) (WExpr.fits_reg (by rw [hE13]; omega))
                  (by simp only [WExpr.eval_reg, hE13]; rw [hM14 idx (le_of_lt hLt)]; omega)
              have hLoad12 : (WExpr.load 12 (.reg 13)).Fits w stIn.mem stIn.arrEnv
                  (Function.update stIn.env 15 r) :=
                WExpr.fits_load (a := 12) (WExpr.fits_reg (by rw [hE13]; omega))
                  (by simp only [WExpr.eval_reg, hE13]; rw [hM12]; omega)
              have hIdxF : (WExpr.add (.load 14 (.reg 13)) (.reg 15)).Fits w stIn.mem stIn.arrEnv
                  (Function.update stIn.env 15 r) :=
                WExpr.fits_add hLoad14 (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hE13]
                      rw [hM14 idx (le_of_lt hLt)]; omega)
              have hSrcIdxF : (WExpr.add (.load 12 (.reg 13)) (.reg 15)).Fits w stIn.mem stIn.arrEnv
                  (Function.update stIn.env 15 r) :=
                WExpr.fits_add hLoad12 (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                      hE13]; rw [hM12]; omega)
              have hValF : (WExpr.load 11 (.add (.load 12 (.reg 13)) (.reg 15))).Fits w stIn.mem
                  stIn.arrEnv (Function.update stIn.env 15 r) :=
                WExpr.fits_load (a := 11) hSrcIdxF (by
                  simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                      Function.update_self, hE13]
                  rw [hM12, hM11]; dsimp only [slotLen] at hr'
                  have := hIso.pool_lt (s.mem (s.arrEnv 12) idx + r) (by omega); omega)
              exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦ ⟨hIdxF, hValF⟩⟩)
            (fun r₁ _ r₂ _ _ _ hEq ↦ by
              simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
                  stIn] at hEq
              omega) with ⟨memO, hEO, hwO, _⟩
        have hCntO : (WExpr.load 13 (.reg 13)).eval w stIn.mem stIn.arrEnv stIn.env =
          slotLen idx := by
          simp only [WExpr.eval_reg, WExpr.eval_load, stIn, Function.update_self]; exact hM13 idx
        refine ⟨by omega, { stIn with mem := memO }, _, _, _, _, hEO,
          fun _ r hr ↦ by
            have hw := hwO r (by rw [hCntO]; exact hr) (by simp)
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), stIn,
                hs4A.2.2.2.2] at hw
            rw [hM14 idx (le_of_lt hLt), hM12, hM11] at hw
            exact hw,
          by rw [hCntO]; simp; omega,
          by simp,
          fun q hR ↦ by
            rcases hR with h1 | ⟨r, _, h2 | ⟨_, h3 | h4⟩⟩
            · simp only [WExpr.reads_reg, WExpr.reads_load] at h1
              rcases h1 with h | h
              · simp at h
              · rw [h, hs4A.2.2.1]; right; right; left; rfl
            · simp at h2
            · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop] at h3
              rcases h3 with (h | h) | h
              · simp at h
              · rw [h, hs4A.2.2.2.1]; right; right; right; rfl
              · simp at h
            · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop] at h4
              rcases h4 with ((h | h) | h) | h
              · simp at h
              · rw [h, hs4A.2.1]; right; left; rfl
              · simp at h
              · rw [h, hs4A.1]; left; rfl,
          fun q ⟨hA, r, hr, _, hIdx⟩ ↦ by
            rw [hCntO] at hr
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
                stIn] at hIdx
            rw [hM14 idx (le_of_lt hLt)] at hIdx
            exact ⟨hA.trans hs4A.2.2.2.2, by omega, by omega⟩⟩)
      (fun i₁ _ i₂ _ hne q ⟨h1, h2⟩ ↦ by
        dsimp only [Tb5, flatOff] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := prefixSum_mono (f := slotLen) (show i₁ + 1 ≤ i₂ by omega); omega
        · have := prefixSum_mono (f := slotLen) (show i₂ + 1 ≤ i₁ by omega); omega)
      (fun _ _ _ _ _ q ⟨hR, hT⟩ ↦ by
        have ha16Au : AllocUnder s.scope (s.nextArr + 1) a16 :=
          AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2))
        rcases hR with h | h | h | h
        · exact hFresh 11 (by decide) (h.symm ▸ hT.1 ▸ AllocUnder.mono (by omega) ha16Au)
        · exact hFresh 12 (by decide) (h.symm ▸ hT.1 ▸ AllocUnder.mono (by omega) ha16Au)
        · exact hFresh 13 (by decide) (h.symm ▸ hT.1 ▸ AllocUnder.mono (by omega) ha16Au)
        · exact hSb2Ne16 (h.symm.trans hT.1)) with
    ⟨m5, st5, W5, D5, R5, T5, hE5, hPost5, hw5, ho5, hW5, hD5, _, _⟩
  have hCnt5 : (WExpr.reg 8).eval w s4.mem s4.arrEnv s4.env = slots := by
    simp [s4, s3, hs2E8]
  rw [hCnt5] at hPost5 hw5 ho5 hW5 hD5
  let s5 : PRAMState := { s4 with mem := m5, nextArr := s4.nextArr + 1 }
  have hm5_ne16 : ∀ aid j, aid ≠ a16 → m5 aid j = m4 aid j := fun aid j hne ↦
    ho5 aid j fun _ _ ht ↦ hne ht.1
  have hm5_15 : ∀ p ≤ P, m5 a15 p = flatOff (p * (t + 1)) := fun p hp ↦
    (hm5_ne16 a15 p hA15Ne16).trans (hm4_15 p hp)
  have hm5_slot : ∀ idx < slots, ∀ r < slotLen idx,
      m5 a16 (flatOff idx + r) = s.mem (s.arrEnv 11) (s.mem (s.arrEnv 12) idx + r) :=
    fun idx hidx r hr ↦ by
      have hOffNext : flatOff idx + slotLen idx = flatOff (idx + 1) :=
        (Finset.sum_range_succ _ _).symm
      rw [hw5 idx hidx a16 (flatOff idx + r) ⟨rfl, by omega, by omega⟩]
      exact hPost5 idx hidx hidx r hr
  -- Locate slot `(p, ℓ, r)` from any `i ∈ [isoOff[p], isoOff[p + 1])`
  have hIsoLocate : ∀ (p : Fin P) (i : ℕ),
      flatOff (p.1 * (t + 1)) ≤ i → i < flatOff ((p.1 + 1) * (t + 1)) →
      ∃ ℓ ≤ t, ∃ r < slotLen (p.1 * (t + 1) + ℓ),
        flatOff (p.1 * (t + 1) + ℓ) + r = i ∧
        m5 a16 i = s.mem (s.arrEnv 11) (s.mem (s.arrEnv 12) (p.1 * (t + 1) + ℓ) + r) := by
    intro p i h1 h2
    have hHiLe : (p.1 + 1) * (t + 1) ≤ slots := Nat.mul_le_mul_right (t + 1) p.isLt
    rcases exists_interval_of_prefixSum (g := slotLen) (K := (p.1 + 1) * (t + 1)) h2 with
      ⟨idx, hidxHi, ha, hb⟩
    have hidxLo : p.1 * (t + 1) ≤ idx := by
      by_contra hLt
      have := prefixSum_mono (f := slotLen) (show idx + 1 ≤ p.1 * (t + 1) by omega)
      dsimp [flatOff] at h1; omega
    have hℓ : idx - p.1 * (t + 1) ≤ t := by
      rw [Nat.add_mul, one_mul] at hidxHi; omega
    have hIdxEq : p.1 * (t + 1) + (idx - p.1 * (t + 1)) = idx := by omega
    have hSucc : ∑ k ∈ Finset.range (idx + 1), slotLen k =
        (∑ k ∈ Finset.range idx, slotLen k) + slotLen idx := Finset.sum_range_succ _ _
    have hr : i - flatOff idx < slotLen idx := by dsimp [flatOff]; omega
    have hEqI : flatOff idx + (i - flatOff idx) = i := by dsimp [flatOff]; omega
    refine ⟨idx - p.1 * (t + 1), hℓ, i - flatOff idx, hIdxEq.symm ▸ hr,
      by rw [hIdxEq]; exact hEqI, ?_⟩
    rw [hIdxEq]; conv_lhs => rw [← hEqI]
    exact hm5_slot idx (lt_of_lt_of_le hidxHi hHiLe) (i - flatOff idx) hr
  have hs5A15 : s5.arrEnv 15 = a15 := by simp [s5, s4, s3]
  have hs5A16 : s5.arrEnv 16 = a16 := by simp [s5, s4]
  have hs5Nx : s5.nextArr = s.nextArr + 4 := rfl
  have hSumW5 : ∑ idx ∈ Finset.range slots, 25 * (slotLen idx + 1) = 25 * (flatTotal + slots) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have hSupD5 : (Finset.range slots).sup (fun _ ↦ (25 : ℕ)) ≤ 25 :=
    Finset.sup_le fun _ _ ↦ le_refl _
  have hClogSlots : Nat.clog 2 slots ≤ t + Nat.clog 2 (t + 1) := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    rw [pow_add]
    exact Nat.mul_le_mul_left (2 ^ t) (Nat.le_pow_clog (by omega) (t + 1))
  have hClogT1 : Nat.clog 2 (t + 1) ≤ t + 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt (Nat.lt_pow_self (by omega)))
  have hL3 : (WExpr.add (.reg 7) (.const 1)).eval w s2.mem s2.arrEnv s2.env = P + 1 := by
    simp [hs2E7]
  have hL4 : (WExpr.reg 9).eval w s3.mem s3.arrEnv s3.env = flatTotal := hs2E9
  refine ⟨s5, _, _, _, _,
    Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    rfl, by rw [hs5Nx]; omega,
    fun r h8 h9 ↦ by simp [s5, s4, s3, s2, s1, List.range_one, Function.update_of_ne h9,
        Function.update_of_ne h8],
    fun r h14 h15 h16 ↦ by simp [s5, s4, s3, s2, s1, List.range_one, Function.update_of_ne h16,
        Function.update_of_ne h15, Function.update_of_ne h14],
    by rw [hs5A15]; exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)),
    by rw [hs5A16]; exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)),
    by rw [hs5A15, hs5Nx]; exact not_allocUnder_cons_of_lt (by omega),
    by rw [hs5A16, hs5Nx]; exact not_allocUnder_cons_of_lt (by omega),
    fun aid j hNA ↦
      (hm5_ne16 aid j (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2))))).trans
        (hm4_pres0 aid j hNA),
    fun p hp ↦ by
      change m5 (s5.arrEnv 15) p ≤ m5 (s5.arrEnv 15) (p + 1)
      rw [hs5A15, hm5_15 p (le_of_lt hp), hm5_15 (p + 1) hp]
      exact prefixSum_mono (Nat.mul_le_mul_right (t + 1) (by omega)),
    by
      change m5 (s5.arrEnv 15) P ≤ n
      rw [hs5A15, hm5_15 P (le_refl P)]; exact hFlatLeN,
    fun p i₁ i₂ a1 a2 b1 b2 hEq ↦ by
      change m5 (s5.arrEnv 15) p.1 ≤ i₁ at a1; change i₁ < m5 (s5.arrEnv 15) (p.1 + 1) at a2
      change m5 (s5.arrEnv 15) p.1 ≤ i₂ at b1; change i₂ < m5 (s5.arrEnv 15) (p.1 + 1) at b2
      change m5 (s5.arrEnv 16) i₁ = m5 (s5.arrEnv 16) i₂ at hEq
      rw [hs5A15, hm5_15 p.1 (le_of_lt p.isLt)] at a1 b1
      rw [hs5A15, hm5_15 (p.1 + 1) p.isLt] at a2 b2
      rw [hs5A16] at hEq
      rcases hIsoLocate p i₁ a1 a2 with ⟨ℓ₁, hℓ1, r₁, hr1, hPos1, hVal1⟩
      rcases hIsoLocate p i₂ b1 b2 with ⟨ℓ₂, hℓ2, r₂, hr2, hPos2, hVal2⟩
      dsimp only [slotLen] at hr1 hr2
      have hB1 := hIso.slot_bounds p.1 p.isLt ℓ₁ hℓ1
      have hB2 := hIso.slot_bounds p.1 p.isLt ℓ₂ hℓ2
      have hPoolEq := hIso.pool_nodup _ (by omega) _ (by omega) (hVal1.symm.trans (hEq.trans hVal2))
      have hℓEq : ℓ₁ = ℓ₂ := by
        by_contra hne
        exact hIso.slot_disj p.1 p.isLt ℓ₁ hℓ1 p.1 p.isLt ℓ₂ hℓ2 (Or.inr hne)
          (s.mem (s.arrEnv 12) (p.1 * (t + 1) + ℓ₁) + r₁)
          (by omega) (by omega) (by omega) (by omega)
      subst hℓEq
      have hrEq : r₁ = r₂ := by omega
      subst hrEq; exact hPos1.symm.trans hPos2,
    fun p v ↦ by
      change (∃ i, m5 (s5.arrEnv 15) p.1 ≤ i ∧ i < m5 (s5.arrEnv 15) (p.1 + 1) ∧
        m5 (s5.arrEnv 16) i = v.1) ↔ _
      rw [hs5A15, hs5A16, hm5_15 p.1 (le_of_lt p.isLt), hm5_15 (p.1 + 1) p.isLt]
      have hSlotM := hIso.slot_mem p v
      simp only [Nat.sub_self, pow_zero, mul_one] at hSlotM
      rw [← hSlotM]
      constructor
      · rintro ⟨i, hi1, hi2, hiv⟩
        rcases hIsoLocate p i hi1 hi2 with ⟨ℓ, hℓ, r, hr, _, hVal⟩
        exact ⟨ℓ, hℓ, r, hr, hVal.symm.trans hiv⟩
      · rintro ⟨ℓ, hℓ, r, hr, hvEq⟩
        have hIdxLt : p.1 * (t + 1) + ℓ < slots := by
          have h1 : (p.1 + 1) * (t + 1) ≤ slots := Nat.mul_le_mul_right (t + 1) p.isLt
          rw [Nat.add_mul, one_mul] at h1; omega
        have hLo : flatOff (p.1 * (t + 1)) ≤ flatOff (p.1 * (t + 1) + ℓ) :=
          prefixSum_mono (by omega)
        have hHi : flatOff (p.1 * (t + 1) + ℓ) + r < flatOff ((p.1 + 1) * (t + 1)) := by
          have hSucc : flatOff (p.1 * (t + 1) + ℓ) + slotLen (p.1 * (t + 1) + ℓ) =
              flatOff (p.1 * (t + 1) + ℓ + 1) := (Finset.sum_range_succ _ _).symm
          have hMo : flatOff (p.1 * (t + 1) + ℓ + 1) ≤ flatOff ((p.1 + 1) * (t + 1)) :=
            prefixSum_mono (by rw [Nat.add_mul, one_mul]; omega)
          dsimp only [slotLen] at hSucc; omega
        exact ⟨flatOff (p.1 * (t + 1) + ℓ) + r, by omega, hHi,
          (hm5_slot _ hIdxLt r hr).trans hvEq⟩,
    fun p i h1 h2 ↦ by
      change m5 (s5.arrEnv 15) p.1 ≤ i at h1; change i < m5 (s5.arrEnv 15) (p.1 + 1) at h2
      change m5 (s5.arrEnv 16) i < n
      rw [hs5A15, hm5_15 p.1 (le_of_lt p.isLt)] at h1
      rw [hs5A15, hm5_15 (p.1 + 1) p.isLt] at h2
      rw [hs5A16]
      rcases hIsoLocate p i h1 h2 with ⟨ℓ, hℓ, r, hr, _, hVal⟩
      dsimp only [slotLen] at hr
      rw [hVal]
      have hB := hIso.slot_bounds p.1 p.isLt ℓ hℓ
      exact hIso.pool_lt _ (by omega),
    by
      rw [hSumW5] at hW5; rw [hL3, hL4]
      simp at hW5 ⊢
      omega,
    by
      simp at hD5 ⊢
      omega⟩

end Papers.arxiv_2608_08296
