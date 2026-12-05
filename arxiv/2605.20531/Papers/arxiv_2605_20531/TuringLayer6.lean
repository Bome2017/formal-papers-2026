module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slim Barkallah, Luke Bailey, Kaiyue Wen,
   Mohammed Abouzaid, Tengyu Ma, "Pseudo-Formalization for Automatic Proof Verification",
   arXiv:2605.20531, https://arxiv.org/abs/2605.20531. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20531.TuringWeights

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layer 6 of the TM Simulator: Key and Query Selection

This module defines Layer 6 (`tmLayer6`) of the fixed-size decoder-only projected pre-norm
Transformer simulator, which selects each token's write-cell key `keyPhi` and read-cell query
`queryPhi` from `{phiSame, phiLeft, phiRight, phiIn}` via exact constant-variance layer
normalization and ReLU gating, and proves `eval_layers_1_to_6`.

## Main definitions

- `L6NormIdx`, `L6FFIdx`: structured finite index types for Layer 6.
- `tmLayer6`: Layer 6 projected pre-norm ReLU MLP.
- `StateAfterL6`: exact residual-stream invariant after Layers 1–6.

## Main results

- `eval_layer6` and `eval_layers_1_to_6`: exact key/query selection on any valid TM trace prefix.
-/

public section

namespace Papers.arxiv_2605_20531

open scoped BigOperators
open Cslib.Turing

/-- Structured index type for Layer 6 pre-norm projection (`18` coordinates, squared norm `13`). -/
abbrev L6NormIdx := (Fin 4 × Fin 2) ⊕ (Fin 2 × Fin 5)

/-- Structured hidden unit index for Layer 6 (`5` gated `(phi, bit)` pairs × `2` coords × `±`,
plus `1` unit for `isInSym + isBOS + isEOS`). -/
abbrev L6FFIdx := (Fin 5 × Fin 2 × Bool) ⊕ Unit

section Layer6

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Readout functional table for Layer 6's 18 balanced pre-norm coordinates. -/
private def l6Readout {State : Type} [DecidableEq Symbol] [DecidableEq State] :
    L6NormIdx → SimSlot Symbol State → ℝ
  | .inl (⟨0, _⟩, c) => slotInd (.phiSame c)
  | .inl (⟨1, _⟩, c) => slotInd (.phiLeft c)
  | .inl (⟨2, _⟩, c) => slotInd (.phiRight c)
  | .inl (⟨3, _⟩, c) => slotInd (.phiIn c)
  | .inr (⟨0, _⟩, ⟨0, _⟩) => fun slot ↦ 2 * slotInd .isBOS slot
  | .inr (⟨0, _⟩, ⟨1, _⟩) => signedBitFunctional .isInSym
  | .inr (⟨0, _⟩, ⟨2, _⟩) => signedBitFunctional .isStepTok
  | .inr (⟨0, _⟩, ⟨3, _⟩) => signedBitFunctional .isMoveLeft
  | .inr (⟨0, _⟩, ⟨4, _⟩) => signedBitFunctional .isMoveStay
  | .inr (⟨1, _⟩, ⟨0, _⟩) => signedBitFunctional .isMoveRight
  | .inr (⟨1, _⟩, ⟨1, _⟩) => signedBitFunctional .isBOS
  | .inr (⟨1, _⟩, ⟨2, _⟩) => signedBitFunctional .isOutSym
  | .inr (⟨1, _⟩, ⟨3, _⟩) => signedBitFunctional .isEOS
  | .inr (⟨1, _⟩, ⟨4, _⟩) => slotInd .constOne

/-- Which `phi` pair (`Fin 4`) and which signed bit (`Fin 2 × Fin 5`) each of the 5 gating
branches of Layer 6 combines. -/
private def l6BranchPhi : Fin 5 → Fin 4
  | ⟨0, _⟩ => 3 -- phiIn
  | ⟨1, _⟩ => 0 -- phiSame
  | ⟨2, _⟩ => 1 -- phiLeft
  | ⟨3, _⟩ => 0 -- phiSame
  | ⟨4, _⟩ => 2 -- phiRight

private def l6BranchBit : Fin 5 → Fin 2 × Fin 5
  | ⟨0, _⟩ => (0, 1) -- isInSym
  | ⟨1, _⟩ => (0, 2) -- isStepTok
  | ⟨2, _⟩ => (0, 3) -- isMoveLeft
  | ⟨3, _⟩ => (0, 4) -- isMoveStay
  | ⟨4, _⟩ => (1, 0) -- isMoveRight

private noncomputable def l6W1Entry (scale : ℝ) (h : L6FFIdx) (p : L6NormIdx ⊕ L6NormIdx) : ℝ :=
  match h, p with
  | .inl (b, c, sgn), .inl (.inl (phiIdx, c')) =>
      if phiIdx = l6BranchPhi b ∧ c' = c then (if sgn then scale else -scale) else 0
  | .inl (b, _, _), .inl (.inr bitIdx) =>
      if bitIdx = l6BranchBit b then scale
      else if bitIdx = (1, 4) then -scale
      else 0
  | .inr (), .inl (.inr bitIdx) =>
      if bitIdx = (0, 1) ∨ bitIdx = (1, 1) ∨ bitIdx = (1, 3) then (1 / 2 : ℝ) * scale
      else if bitIdx = (1, 4) then (3 / 2 : ℝ) * scale
      else 0
  | _, _ => 0

/-- Layer 6: select `keyPhi` and `queryPhi` by gating `phiSame/Left/Right/In` with token bits. -/
noncomputable def tmLayer6 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  let eSlot := simSlotFin tm
  let eN := doubleEquiv L6NormIdx
  let eFF := Fintype.equivFin L6FFIdx
  let scale : ℝ := Real.sqrt ((13 : ℝ) / (Fintype.card L6NormIdx : ℝ))
  let ff : FeedForwardBlock (simDim tm)
      (2 * Fintype.card L6NormIdx) (Fintype.card L6FFIdx) :=
    { proj := balancedProj eN eSlot l6Readout
      w1 := matOf eFF eN (l6W1Entry scale)
      b1 := 0
      w2 := matOf eSlot eFF fun slot h ↦
        match h with
        | .inl (b, c, sgn) =>
            let target := if b.val < 2 then SimSlot.keyPhi c else SimSlot.queryPhi c
            if slot = target then (if sgn then 1 else -1) else 0
        | .inr () => if slot = .queryPhi 1 then 1 else 0
      b2 := 0 }
  exact mlpOnlyLayer ff

/-- Residual stream specification after Layers 1 through 6 on any prefix of a valid TM trace. -/
structure StateAfterL6 (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ)
    {S : ℕ} (X : Fin S → Fin (simDim tm) → ℝ) : Prop where
  constOne (i : Fin S) : X i (simSlotFin tm .constOne) = 1
  isBOS (i : Fin S) :
    X i (simSlotFin tm .isBOS) = if tokIsBos (traceTok tm input output T i.val) then 1 else 0
  isInSym (i : Fin S) :
    X i (simSlotFin tm .isInSym) = if tokIsInSym (traceTok tm input output T i.val) then 1 else 0
  isStepTok (i : Fin S) :
    X i (simSlotFin tm .isStepTok) =
      if tokIsStepTok (traceTok tm input output T i.val) then 1 else 0
  isOutSym (i : Fin S) :
    X i (simSlotFin tm .isOutSym) =
      if tokIsOutSym (traceTok tm input output T i.val) then 1 else 0
  isEOS (i : Fin S) :
    X i (simSlotFin tm .isEOS) = if tokIsEos (traceTok tm input output T i.val) then 1 else 0
  isWrite (i : Fin S) :
    X i (simSlotFin tm .isWrite) = if tokIsWrite (traceTok tm input output T i.val) then 1 else 0
  isMoveStay (i : Fin S) :
    X i (simSlotFin tm .isMoveStay) =
      if tokIsStepTok (traceTok tm input output T i.val) &&
          decide (tokDelta tm (traceTok tm input output T i.val) = 0) then 1 else 0
  curState (i : Fin S) (q : Option tm.State) :
    X i (simSlotFin tm (.curState q)) =
      by classical exact if tokNextState tm (traceTok tm input output T i.val) = q then 1 else 0
  oldSym (i : Fin S) (a : Option Symbol) :
    X i (simSlotFin tm (.oldSym a)) = optSymOneHot (tokOldSym (traceTok tm input output T i.val)) a
  newSym (i : Fin S) (a : Option Symbol) :
    X i (simSlotFin tm (.newSym a)) =
      optSymOneHot (tokNewSym tm (traceTok tm input output T i.val)) a
  isPosOne (i : Fin S) :
    X i (simSlotFin tm .isPosOne) = if i.val = 1 then 1 else 0
  keyPhi (i : Fin S) (c : Fin 2) :
    X i (simSlotFin tm (.keyPhi c)) =
      if tokIsWrite (traceTok tm input output T i.val) then
        phiVec (traceWriteCell tm input T i.val) c
      else 0
  queryPhi (i : Fin S) (c : Fin 2) :
    X i (simSlotFin tm (.queryPhi c)) =
      if tokIsEos (traceTok tm input output T i.val) then phiVec 0 c
      else phiVec (traceQueryCell tm input T i.val) c
  attPhi_zero (i : Fin S) (c : Fin 2) : X i (simSlotFin tm (.attPhi c)) = 0
  attDelta_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.attDelta a)) = 0
  mismatchNorm_zero (i : Fin S) : X i (simSlotFin tm .mismatchNorm) = 0
  matchBit_zero (i : Fin S) : X i (simSlotFin tm .matchBit) = 0
  rawSym_zero (i : Fin S) (a : Symbol) : X i (simSlotFin tm (.rawSym a)) = 0
  scaledSym_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.scaledSym a)) = 0
  attSym_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.attSym a)) = 0
  trueSym_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.trueSym a)) = 0
  outLogit_zero (i : Fin S) (v : SimVocab Symbol tm.State) : X i (simSlotFin tm (.outLogit v)) = 0

/-- Exact evaluation of Layer 6 starting from `StateAfterL5`. -/
theorem eval_layer6 {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    (hv : ValidTrace tm input output T) (hS : S ≤ (fullTrace tm input output T).length)
    {X₅ : Fin S → Fin (simDim tm) → ℝ} (h5 : StateAfterL5 tm input output T X₅) :
    StateAfterL6 tm input output T ((tmLayer6 tm).apply X₅) := by
  classical
  have hslot : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      (tmLayer6 tm).apply X₅ i (simSlotFin tm s) = X₅ i (simSlotFin tm s) +
        (if s = .keyPhi 0 then
           if tokIsWrite (traceTok tm input output T i.val) then
             phiVec (traceWriteCell tm input T i.val) 0 else 0
         else if s = .keyPhi 1 then
           if tokIsWrite (traceTok tm input output T i.val) then
             phiVec (traceWriteCell tm input T i.val) 1 else 0
         else if s = .queryPhi 0 then
           if tokIsEos (traceTok tm input output T i.val) then phiVec 0 0
           else phiVec (traceQueryCell tm input T i.val) 0
         else if s = .queryPhi 1 then
           if tokIsEos (traceTok tm input output T i.val) then phiVec 0 1
           else phiVec (traceQueryCell tm input T i.val) 1
         else 0) := by
    intro i s
    set tok := traceTok tm input output T i.val
    have hilt : i.val < (fullTrace tm input output T).length := Nat.lt_of_lt_of_le i.isLt hS
    set eN := doubleEquiv L6NormIdx
    set eFF := Fintype.equivFin L6FFIdx
    set scale : ℝ := Real.sqrt ((13 : ℝ) / (Fintype.card L6NormIdx : ℝ))
    let u : L6NormIdx → ℝ := fun r ↦ ∑ c, l6Readout r c * X₅ i (simSlotFin tm c)
    have h1 := h5.constOne i
    have hbos0 : X₅ i (simSlotFin tm .isBOS) = if i.val = 0 then 1 else 0 := by
      rw [h5.isBOS i]
      by_cases h0 : i.val = 0
      · have hbos : tokIsBos (traceTok tm input output T i.val) = true :=
          (hv.traceTok_isBos_iff hilt).mpr h0
        rw [hbos]; simp [h0]
      · have hf : ¬ (tokIsBos tok = true) := by rw [hv.traceTok_isBos_iff hilt]; exact h0
        simp [tok, hf, h0]
    have hu_phi : ∀ (p : Fin 4) (c : Fin 2),
        u (.inl (p, c)) =
          match p with
          | ⟨0, _⟩ => X₅ i (simSlotFin tm (.phiSame c))
          | ⟨1, _⟩ => X₅ i (simSlotFin tm (.phiLeft c))
          | ⟨2, _⟩ => X₅ i (simSlotFin tm (.phiRight c))
          | ⟨3, _⟩ => X₅ i (simSlotFin tm (.phiIn c)) := by
      intro p c
      fin_cases p <;> simp [u, l6Readout, sum_slotInd]
    have hu_bit : ∀ (p : Fin 2 × Fin 5),
        u (.inr p) =
          match p with
          | (⟨0, _⟩, ⟨0, _⟩) => 2 * X₅ i (simSlotFin tm .isBOS)
          | (⟨0, _⟩, ⟨1, _⟩) => 2 * X₅ i (simSlotFin tm .isInSym) - 1
          | (⟨0, _⟩, ⟨2, _⟩) => 2 * X₅ i (simSlotFin tm .isStepTok) - 1
          | (⟨0, _⟩, ⟨3, _⟩) => 2 * X₅ i (simSlotFin tm .isMoveLeft) - 1
          | (⟨0, _⟩, ⟨4, _⟩) => 2 * X₅ i (simSlotFin tm .isMoveStay) - 1
          | (⟨1, _⟩, ⟨0, _⟩) => 2 * X₅ i (simSlotFin tm .isMoveRight) - 1
          | (⟨1, _⟩, ⟨1, _⟩) => 2 * X₅ i (simSlotFin tm .isBOS) - 1
          | (⟨1, _⟩, ⟨2, _⟩) => 2 * X₅ i (simSlotFin tm .isOutSym) - 1
          | (⟨1, _⟩, ⟨3, _⟩) => 2 * X₅ i (simSlotFin tm .isEOS) - 1
          | (⟨1, _⟩, ⟨4, _⟩) => 1 := by
      rintro ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [u, l6Readout, sum_slotInd, sum_signedBitFunctional, mul_assoc, ← Finset.mul_sum, h1]
    have hbitSq : ∀ b : Bool, (2 * (if b then (1 : ℝ) else 0) - 1) ^ 2 = 1 := by
      intro b; cases b <;> norm_num
    have hsq13 : ∑ r : L6NormIdx, (u r) ^ 2 = 13 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_five, hu_phi, hu_bit]
      have hphi_sum :
          (X₅ i (simSlotFin tm (.phiSame 0)) ^ 2 + X₅ i (simSlotFin tm (.phiSame 1)) ^ 2) +
          (X₅ i (simSlotFin tm (.phiLeft 0)) ^ 2 + X₅ i (simSlotFin tm (.phiLeft 1)) ^ 2) +
          (X₅ i (simSlotFin tm (.phiRight 0)) ^ 2 + X₅ i (simSlotFin tm (.phiRight 1)) ^ 2) +
          (X₅ i (simSlotFin tm (.phiIn 0)) ^ 2 + X₅ i (simSlotFin tm (.phiIn 1)) ^ 2) +
          (2 * X₅ i (simSlotFin tm .isBOS)) ^ 2 = 4 := by
        rw [h5.phiSame i 0, h5.phiSame i 1, h5.phiLeft i 0, h5.phiLeft i 1,
          h5.phiRight i 0, h5.phiRight i 1, h5.phiIn i 0, h5.phiIn i 1, hbos0]
        by_cases h0 : i.val = 0
        · simp [h0]; norm_num
        · simp only [h0, ↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero]
          linarith [phiVec_sq_sum (traceHeadBefore tm input T i.val),
            phiVec_sq_sum (traceHeadBefore tm input T i.val - 1),
            phiVec_sq_sum (traceHeadBefore tm input T i.val + 1),
            phiVec_sq_sum ((min (i.val - 1) input.length : ℕ) : ℤ)]
      rw [h5.isInSym i, h5.isStepTok i, h5.isMoveLeft i, h5.isMoveStay i,
        h5.isMoveRight i, h5.isBOS i, h5.isOutSym i, h5.isEOS i] at *
      simp only [hbitSq]
      linarith
    have hnorm : ∀ r : L6NormIdx,
        scale * layerNorm (balancedOfEquiv eN u) (eN (.inl r)) = u r := by
      intro r
      simpa [scale] using scale_mul_layerNorm_balanced eN (S := 13) (by norm_num) hsq13 r
    -- Evaluate Layer 6 MLP.
    simp only [tmLayer6, mlpOnlyLayer_apply]
    change X₅ i (simSlotFin tm s) + FeedForwardBlock.apply _ (X₅ i) (simSlotFin tm s) = _
    congr 1
    rw [FeedForwardBlock.apply_eq, balancedProj_mulVec, add_zero, add_zero]
    rw [matOf_mulVec (simSlotFin tm) eFF]
    simp only [reluVec_apply]
    -- Compute `w1 * LN(proj * X₅ i)` on every hidden unit `h : L6FFIdx`.
    have hw1_inl : ∀ (b : Fin 5) (c : Fin 2) (sgn : Bool),
        (matOf eFF eN (l6W1Entry scale)).mulVec (layerNorm (balancedOfEquiv eN u))
            (eFF (.inl (b, c, sgn))) =
          (if sgn then 1 else -1) * u (.inl (l6BranchPhi b, c)) + u (.inr (l6BranchBit b)) - 1 := by
      intro b c sgn
      rw [matOf_mulVec, Fintype.sum_sum_type]
      simp only [l6W1Entry, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type]
      have hpart1 :
          ∑ x : Fin 4 × Fin 2,
            (if x.1 = l6BranchPhi b ∧ x.2 = c then (if sgn then scale else -scale) else 0) *
              layerNorm (balancedOfEquiv eN u) (eN (.inl (.inl x))) =
          (if sgn then 1 else -1) * u (.inl (l6BranchPhi b, c)) := by
        rw [Finset.sum_eq_single (l6BranchPhi b, c)]
        · simp only [and_self, ↓reduceIte]
          cases sgn <;> simp [hnorm]
        · intro x _ hx
          have : ¬ (x.1 = l6BranchPhi b ∧ x.2 = c) := fun ⟨h1', h2'⟩ ↦ hx (Prod.ext h1' h2')
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hne : l6BranchBit b ≠ (1, 4) := by fin_cases b <;> decide
      have hpart2 :
          ∑ x : Fin 2 × Fin 5,
            (if x = l6BranchBit b then scale else if x = (1, 4) then -scale else 0) *
              layerNorm (balancedOfEquiv eN u) (eN (.inl (.inr x))) =
          u (.inr (l6BranchBit b)) - 1 := by
        have hsp : ∀ x : Fin 2 × Fin 5,
            (if x = l6BranchBit b then scale else if x = (1, 4) then -scale else 0) *
              layerNorm (balancedOfEquiv eN u) (eN (.inl (.inr x))) =
            (if x = l6BranchBit b then scale * layerNorm (balancedOfEquiv eN u) (eN (.inl (.inr x)))
              else 0) +
            (if x = (1, 4) then -(scale * layerNorm (balancedOfEquiv eN u) (eN (.inl (.inr x))))
              else 0) := by
          intro x
          by_cases hx1 : x = l6BranchBit b
          · subst hx1; simp [hne]
          · by_cases hx2 : x = (1, 4)
            · subst hx2; simp [hx1]
            · simp [hx1, hx2]
        simp_rw [hsp, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hnorm]
        have hu14 : u (.inr (1, 4)) = 1 := hu_bit (1, 4)
        rw [hu14]
        ring
      rw [hpart1, hpart2]
      ring
    have hw1_inr :
        (matOf eFF eN (l6W1Entry scale)).mulVec (layerNorm (balancedOfEquiv eN u))
            (eFF (.inr ())) =
          X₅ i (simSlotFin tm .isInSym) + X₅ i (simSlotFin tm .isBOS) +
            X₅ i (simSlotFin tm .isEOS) := by
      rw [matOf_mulVec, Fintype.sum_sum_type]
      simp only [l6W1Entry, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type,
        zero_add]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_five]
      simp only [Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, and_true,
        or_self, or_false, or_true, ↓reduceIte, zero_mul, add_zero, zero_add,
        mul_assoc, hnorm, hu_bit]
      ring
    -- Helper: collapse `∑ sgn : Bool` for each `(b, c)` via `relu_gate_unit`.
    have hbranch_bit_val : ∀ b : Fin 5,
        ∃ flag : Bool, u (.inr (l6BranchBit b)) = 2 * (if flag then (1 : ℝ) else 0) - 1 ∧
          (if flag then (1 : ℝ) else 0) =
            match b with
            | ⟨0, _⟩ => X₅ i (simSlotFin tm .isInSym)
            | ⟨1, _⟩ => X₅ i (simSlotFin tm .isStepTok)
            | ⟨2, _⟩ => X₅ i (simSlotFin tm .isMoveLeft)
            | ⟨3, _⟩ => X₅ i (simSlotFin tm .isMoveStay)
            | ⟨4, _⟩ => X₅ i (simSlotFin tm .isMoveRight) := by
      intro b
      fin_cases b
      · exact ⟨tokIsInSym tok, by rw [l6BranchBit, hu_bit, h5.isInSym i], (h5.isInSym i).symm⟩
      · exact ⟨tokIsStepTok tok, by rw [l6BranchBit, hu_bit, h5.isStepTok i], (h5.isStepTok i).symm⟩
      · exact ⟨tokIsStepTok tok && decide (tokDelta tm tok = -1),
          by rw [l6BranchBit, hu_bit, h5.isMoveLeft i], (h5.isMoveLeft i).symm⟩
      · exact ⟨tokIsStepTok tok && decide (tokDelta tm tok = 0),
          by rw [l6BranchBit, hu_bit, h5.isMoveStay i], (h5.isMoveStay i).symm⟩
      · exact ⟨(tokIsStepTok tok && decide (tokDelta tm tok = 1)) || tokIsOutSym tok,
          by rw [l6BranchBit, hu_bit, h5.isMoveRight i], (h5.isMoveRight i).symm⟩
    have hphi_abs : ∀ (p : Fin 4) (c : Fin 2), |u (.inl (p, c))| ≤ 1 := by
      intro p c
      fin_cases p <;>
        (simp only [hu_phi, h5.phiSame, h5.phiLeft, h5.phiRight, h5.phiIn]
         split_ifs <;> [simp; exact phiVec_abs_le_one _ c])
    have hbool_collapse : ∀ (b : Fin 5) (c : Fin 2),
        relu (1 * u (.inl (l6BranchPhi b, c)) + u (.inr (l6BranchBit b)) - 1) -
        relu ((-1) * u (.inl (l6BranchPhi b, c)) + u (.inr (l6BranchBit b)) - 1) =
        (match b with
         | ⟨0, _⟩ => X₅ i (simSlotFin tm .isInSym)
         | ⟨1, _⟩ => X₅ i (simSlotFin tm .isStepTok)
         | ⟨2, _⟩ => X₅ i (simSlotFin tm .isMoveLeft)
         | ⟨3, _⟩ => X₅ i (simSlotFin tm .isMoveStay)
         | ⟨4, _⟩ => X₅ i (simSlotFin tm .isMoveRight)) * u (.inl (l6BranchPhi b, c)) := by
      intro b c
      obtain ⟨flag, hflag, hval⟩ := hbranch_bit_val b
      rw [hflag, ← hval]
      have hb : (if flag then (1 : ℝ) else 0) = 0 ∨ (if flag then (1 : ℝ) else 0) = 1 := by
        cases flag <;> simp
      have h1' : 1 * u (.inl (l6BranchPhi b, c)) + (2 * (if flag then (1 : ℝ) else 0) - 1) - 1 =
          u (.inl (l6BranchPhi b, c)) + 2 * (if flag then (1 : ℝ) else 0) - 2 := by ring
      have h2' : (-1) * u (.inl (l6BranchPhi b, c)) + (2 * (if flag then (1 : ℝ) else 0) - 1) - 1 =
          -u (.inl (l6BranchPhi b, c)) + 2 * (if flag then (1 : ℝ) else 0) - 2 := by ring
      rw [h1', h2']
      exact relu_gate_unit hb (hphi_abs (l6BranchPhi b) c)
    -- Collapse the `w2` sum over `L6FFIdx = (Fin 5 × Fin 2 × Bool) ⊕ Unit`.
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    change (∑ x : Fin 5 × Fin 2 × Bool,
      (if s = (if x.1.val < 2 then SimSlot.keyPhi x.2.1 else SimSlot.queryPhi x.2.1) then
          (if x.2.2 then (1 : ℝ) else -1) else 0) *
        relu ((matOf eFF eN (l6W1Entry scale)).mulVec
          (layerNorm (balancedOfEquiv eN u)) (eFF (.inl x)))) +
      (if s = .queryPhi 1 then 1 else 0) *
        relu ((matOf eFF eN (l6W1Entry scale)).mulVec
          (layerNorm (balancedOfEquiv eN u)) (eFF (.inr ()))) = _
    rw [hw1_inr]
    have hsum_inl :
        ∑ x : Fin 5 × Fin 2 × Bool,
          (if s = (if x.1.val < 2 then SimSlot.keyPhi x.2.1 else SimSlot.queryPhi x.2.1) then
              (if x.2.2 then (1 : ℝ) else -1) else 0) *
            relu ((matOf eFF eN (l6W1Entry scale)).mulVec
              (layerNorm (balancedOfEquiv eN u)) (eFF (.inl x))) =
        ∑ b : Fin 5, ∑ c : Fin 2,
          (if s = (if b.val < 2 then SimSlot.keyPhi c else SimSlot.queryPhi c) then
            (match b with
             | ⟨0, _⟩ => X₅ i (simSlotFin tm .isInSym)
             | ⟨1, _⟩ => X₅ i (simSlotFin tm .isStepTok)
             | ⟨2, _⟩ => X₅ i (simSlotFin tm .isMoveLeft)
             | ⟨3, _⟩ => X₅ i (simSlotFin tm .isMoveStay)
             | ⟨4, _⟩ => X₅ i (simSlotFin tm .isMoveRight)) * u (.inl (l6BranchPhi b, c))
           else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [hw1_inl, ↓reduceIte, Bool.false_eq_true]
      by_cases hs : s = (if b.val < 2 then SimSlot.keyPhi c else SimSlot.queryPhi c)
      · simp only [hs, ↓reduceIte, one_mul, neg_mul]
        simpa [sub_eq_add_neg] using hbool_collapse b c
      · simp only [hs, ↓reduceIte, zero_mul, add_zero]
    rw [hsum_inl]
    have hnonneg_extra : 0 ≤ X₅ i (simSlotFin tm .isInSym) + X₅ i (simSlotFin tm .isBOS) +
        X₅ i (simSlotFin tm .isEOS) := by
      rw [h5.isInSym i, h5.isBOS i, h5.isEOS i]; split_ifs <;> norm_num
    rw [relu_of_nonneg hnonneg_extra]
    have hphi0_0 : phiVec 0 0 = 0 ∧ phiVec 0 1 = 1 := by
      have hsc := layerNorm_phi_scaled (k := 1) (by decide) 0
      set v0 : Fin 4 → ℝ :=
        ![((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ), 1 / ((1 : ℕ) : ℝ),
          -(((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)), -(1 / ((1 : ℕ) : ℝ))]
      have hmean : ∑ r : Fin 4, v0 r = 0 := by
        simp only [v0, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        norm_num
      have hsq0 : ∑ r : Fin 4, (v0 r) ^ 2 = 2 := by
        simp only [v0, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        norm_num
      have hln0 : layerNorm v0 0 = 0 := by
        rw [layerNorm_apply_of_mean_zero_of_sq_pos (by decide : 0 < 4) hmean (by linarith)]
        simp [v0]
      have hln1 : layerNorm v0 1 = Real.sqrt 2 := by
        rw [layerNorm_apply_of_mean_zero_of_sq_pos (by decide : 0 < 4) hmean (by linarith), hsq0]
        have hv1 : v0 1 = 1 := by simp [v0]
        rw [hv1, Nat.cast_ofNat]
        have hhalf : (2 : ℝ) / 4 = 1 / 2 := by norm_num
        rw [hhalf, Real.sqrt_div (by norm_num), Real.sqrt_one]
        field_simp
      have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      constructor
      · have h0' : Real.sqrt 2 * phiVec 0 0 = 0 := hsc.1.symm.trans hln0
        exact (mul_eq_zero.mp h0').resolve_left hs2
      · have h1' : Real.sqrt 2 * phiVec 0 1 = Real.sqrt 2 := hsc.2.symm.trans hln1
        exact mul_left_cancel₀ hs2 (by simpa using h1')
    -- Now evaluate for each slot `s` cleanly!
    by_cases hk : ∃ c : Fin 2, s = .keyPhi c
    · obtain ⟨c, rfl⟩ := hk
      have hne_q : SimSlot.keyPhi c ≠ (SimSlot.queryPhi 1 : SimSlot Symbol tm.State) := by simp
      simp only [hne_q, ↓reduceIte, zero_mul, add_zero]
      rw [Fin.sum_univ_five]
      have hsum_k :
          (∑ c' : Fin 2, if SimSlot.keyPhi c = (SimSlot.keyPhi c' : SimSlot Symbol tm.State) then
              X₅ i (simSlotFin tm .isInSym) * u (.inl (3, c')) else 0) +
          (∑ c' : Fin 2, if SimSlot.keyPhi c = (SimSlot.keyPhi c' : SimSlot Symbol tm.State) then
              X₅ i (simSlotFin tm .isStepTok) * u (.inl (0, c')) else 0) + 0 + 0 + 0 =
          X₅ i (simSlotFin tm .isInSym) * X₅ i (simSlotFin tm (.phiIn c)) +
            X₅ i (simSlotFin tm .isStepTok) * X₅ i (simSlotFin tm (.phiSame c)) := by
        simp only [SimSlot.keyPhi.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          add_zero, hu_phi]
      have hclean :
          (∑ c' : Fin 2, if SimSlot.keyPhi c = (SimSlot.keyPhi c' : SimSlot Symbol tm.State) then
              X₅ i (simSlotFin tm .isInSym) * u (.inl (3, c')) else 0) +
          (∑ c' : Fin 2, if SimSlot.keyPhi c = (SimSlot.keyPhi c' : SimSlot Symbol tm.State) then
              X₅ i (simSlotFin tm .isStepTok) * u (.inl (0, c')) else 0) + 0 + 0 + 0 =
          if c = 0 then
            if tokIsWrite tok then phiVec (traceWriteCell tm input T i.val) 0 else 0
          else if tokIsWrite tok then phiVec (traceWriteCell tm input T i.val) 1 else 0 := by
        rw [hsum_k, h5.isInSym i, h5.isStepTok i, h5.phiIn i c, h5.phiSame i c]
        change (if tokIsInSym tok then (1 : ℝ) else 0) * _ +
            (if tokIsStepTok tok then (1 : ℝ) else 0) * _ = _
        cases htok : tok with
        | bos =>
          have h0 : i.val = 0 := (hv.traceTok_isBos_iff hilt).mp (by simp [tok, htok])
          fin_cases c <;> simp [h0]
        | inSym a =>
          have hne0 : i.val ≠ 0 := by
            intro h0; have : tok = .bos := by simp [tok, h0, traceTok_zero]
            rw [htok] at this; cases this
          have hwc := hv.traceWriteCell_inSym hilt (by simp [tok, htok])
          fin_cases c <;> simp [hne0, hwc]
        | stepTok q a =>
          have hne0 : i.val ≠ 0 := by
            intro h0; have : tok = .bos := by simp [tok, h0, traceTok_zero]
            rw [htok] at this; cases this
          have hwc := hv.traceWriteCell_stepTok hilt (by simp [tok, htok])
          fin_cases c <;> simp [hne0, hwc]
        | outSym a => fin_cases c <;> simp
        | eos => fin_cases c <;> simp
      fin_cases c <;> simpa [l6BranchPhi] using hclean
    · by_cases hq : ∃ c : Fin 2, s = .queryPhi c
      · obtain ⟨c, rfl⟩ := hq
        rw [Fin.sum_univ_five]
        have hsum_q :
            0 + 0 +
            (∑ c' : Fin 2, if SimSlot.queryPhi c = (SimSlot.queryPhi c' : SimSlot Symbol tm.State)
              then X₅ i (simSlotFin tm .isMoveLeft) * u (.inl (1, c')) else 0) +
            (∑ c' : Fin 2, if SimSlot.queryPhi c = (SimSlot.queryPhi c' : SimSlot Symbol tm.State)
              then X₅ i (simSlotFin tm .isMoveStay) * u (.inl (0, c')) else 0) +
            (∑ c' : Fin 2, if SimSlot.queryPhi c = (SimSlot.queryPhi c' : SimSlot Symbol tm.State)
              then X₅ i (simSlotFin tm .isMoveRight) * u (.inl (2, c')) else 0) =
            X₅ i (simSlotFin tm .isMoveLeft) * X₅ i (simSlotFin tm (.phiLeft c)) +
            X₅ i (simSlotFin tm .isMoveStay) * X₅ i (simSlotFin tm (.phiSame c)) +
            X₅ i (simSlotFin tm .isMoveRight) * X₅ i (simSlotFin tm (.phiRight c)) := by
          simp only [SimSlot.queryPhi.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            zero_add, hu_phi]
        have hclean :
            (0 + 0 +
            (∑ c' : Fin 2, if SimSlot.queryPhi c = (SimSlot.queryPhi c' : SimSlot Symbol tm.State)
              then X₅ i (simSlotFin tm .isMoveLeft) * u (.inl (1, c')) else 0) +
            (∑ c' : Fin 2, if SimSlot.queryPhi c = (SimSlot.queryPhi c' : SimSlot Symbol tm.State)
              then X₅ i (simSlotFin tm .isMoveStay) * u (.inl (0, c')) else 0) +
            (∑ c' : Fin 2, if SimSlot.queryPhi c = (SimSlot.queryPhi c' : SimSlot Symbol tm.State)
              then X₅ i (simSlotFin tm .isMoveRight) * u (.inl (2, c')) else 0)) +
            (if SimSlot.queryPhi c = (SimSlot.queryPhi 1 : SimSlot Symbol tm.State) then (1 : ℝ)
              else 0) * (X₅ i (simSlotFin tm .isInSym) + X₅ i (simSlotFin tm .isBOS) +
                X₅ i (simSlotFin tm .isEOS)) =
            if tokIsEos tok then phiVec 0 c else phiVec (traceQueryCell tm input T i.val) c := by
          rw [hsum_q, h5.isMoveLeft i, h5.isMoveStay i, h5.isMoveRight i,
            h5.isInSym i, h5.isBOS i, h5.isEOS i, h5.phiLeft i c, h5.phiSame i c, h5.phiRight i c]
          change (if tokIsStepTok tok && decide (tokDelta tm tok = -1) then (1 : ℝ) else 0) * _ +
              (if tokIsStepTok tok && decide (tokDelta tm tok = 0) then (1 : ℝ) else 0) * _ +
              (if (tokIsStepTok tok && decide (tokDelta tm tok = 1)) || tokIsOutSym tok then (1 : ℝ)
                else 0) * _ +
              (if SimSlot.queryPhi c = (SimSlot.queryPhi 1 : SimSlot Symbol tm.State) then (1 : ℝ)
                else 0) *
                ((if tokIsInSym tok then (1 : ℝ) else 0) + (if tokIsBos tok then (1 : ℝ) else 0) +
                  (if tokIsEos tok then (1 : ℝ) else 0)) = _
          cases htok : tok with
          | bos =>
            have h0 : i.val = 0 := (hv.traceTok_isBos_iff hilt).mp (by simp [tok, htok])
            have hqc : traceQueryCell tm input T i.val = 0 :=
              ValidTrace.traceQueryCell_eq_zero_of_le (by omega)
            fin_cases c <;> simp [hqc, hphi0_0.1, hphi0_0.2]
          | inSym a =>
            have hin := ((hv.traceTok_isInSym_iff hilt).mp (by simp [tok, htok])).2
            have hqc : traceQueryCell tm input T i.val = 0 :=
              ValidTrace.traceQueryCell_eq_zero_of_le hin
            fin_cases c <;> simp [hqc, hphi0_0.1, hphi0_0.2]
          | eos =>
            fin_cases c <;> simp [hphi0_0.1, hphi0_0.2]
          | outSym a =>
            have hne0 : i.val ≠ 0 := by
              intro h0; have : tok = .bos := by simp [tok, h0, traceTok_zero]
              rw [htok] at this; cases this
            have hqc := hv.traceHeadBefore_add_tokDelta hilt (Or.inr (by simp [tok, htok]))
            have htok' : traceTok tm input output T i.val = .outSym a := htok
            rw [htok', tokDelta_outSym] at hqc
            fin_cases c <;> simp [hne0, hqc]
          | stepTok q a =>
            have hne0 : i.val ≠ 0 := by
              intro h0; have : tok = .bos := by simp [tok, h0, traceTok_zero]
              rw [htok] at this; cases this
            have hqc := hv.traceHeadBefore_add_tokDelta hilt (Or.inl (by simp [tok, htok]))
            have htok' : traceTok tm input output T i.val = .stepTok q a := htok
            rw [htok', tokDelta_stepTok] at hqc
            cases hd : (tm.tr q a).1.movement with
            | none =>
              simp only [hd, dirDelta_none, add_zero] at hqc
              fin_cases c <;> simp [hne0, hd, hqc]
            | some d =>
              cases d with
              | left =>
                simp only [hd, dirDelta_left] at hqc
                have hqc' : traceHeadBefore tm input T i.val - 1 =
                    traceQueryCell tm input T i.val := by omega
                fin_cases c <;> simp [hne0, hd, hqc']
              | right =>
                simp only [hd, dirDelta_right] at hqc
                fin_cases c <;> simp [hne0, hd, hqc]
        fin_cases c <;> simpa [l6BranchPhi] using hclean
      · have hnk0 : s ≠ .keyPhi 0 := fun h ↦ hk ⟨0, h⟩
        have hnk1 : s ≠ .keyPhi 1 := fun h ↦ hk ⟨1, h⟩
        have hnq0 : s ≠ .queryPhi 0 := fun h ↦ hq ⟨0, h⟩
        have hnq1 : s ≠ .queryPhi 1 := fun h ↦ hq ⟨1, h⟩
        have hzero :
            ∑ b : Fin 5, ∑ c : Fin 2,
              (if s = (if b.val < 2 then SimSlot.keyPhi c else SimSlot.queryPhi c) then
                (match b with
                 | ⟨0, _⟩ => X₅ i (simSlotFin tm .isInSym)
                 | ⟨1, _⟩ => X₅ i (simSlotFin tm .isStepTok)
                 | ⟨2, _⟩ => X₅ i (simSlotFin tm .isMoveLeft)
                 | ⟨3, _⟩ => X₅ i (simSlotFin tm .isMoveStay)
                 | ⟨4, _⟩ => X₅ i (simSlotFin tm .isMoveRight)) * u (.inl (l6BranchPhi b, c))
               else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          fin_cases c <;> by_cases hb : b.val < 2 <;> simp [hb, hnk0, hnk1, hnq0, hnq1]
        rw [hzero]
        simp [hnk0, hnk1, hnq0, hnq1]
  refine
    { constOne := fun i ↦ by simp [hslot, h5.constOne]
      isBOS := fun i ↦ by simp [hslot, h5.isBOS]
      isInSym := fun i ↦ by simp [hslot, h5.isInSym]
      isStepTok := fun i ↦ by simp [hslot, h5.isStepTok]
      isOutSym := fun i ↦ by simp [hslot, h5.isOutSym]
      isEOS := fun i ↦ by simp [hslot, h5.isEOS]
      isWrite := fun i ↦ by simp [hslot, h5.isWrite]
      isMoveStay := fun i ↦ by simp [hslot, h5.isMoveStay]
      curState := fun i q ↦ by simp [hslot, h5.curState]
      oldSym := fun i a ↦ by simp [hslot, h5.oldSym]
      newSym := fun i a ↦ by simp [hslot, h5.newSym]
      isPosOne := fun i ↦ by simp [hslot, h5.isPosOne]
      keyPhi := fun i c ↦ by fin_cases c <;> simp [hslot, h5.keyPhi_zero]
      queryPhi := fun i c ↦ by fin_cases c <;> simp [hslot, h5.queryPhi_zero]
      attPhi_zero := fun i c ↦ by simp [hslot, h5.attPhi_zero]
      attDelta_zero := fun i a ↦ by simp [hslot, h5.attDelta_zero]
      mismatchNorm_zero := fun i ↦ by simp [hslot, h5.mismatchNorm_zero]
      matchBit_zero := fun i ↦ by simp [hslot, h5.matchBit_zero]
      rawSym_zero := fun i a ↦ by simp [hslot, h5.rawSym_zero]
      scaledSym_zero := fun i a ↦ by simp [hslot, h5.scaledSym_zero]
      attSym_zero := fun i a ↦ by simp [hslot, h5.attSym_zero]
      trueSym_zero := fun i a ↦ by simp [hslot, h5.trueSym_zero]
      outLogit_zero := fun i v ↦ by simp [hslot, h5.outLogit_zero] }

/-- Exact evaluation of Layers 1 through 6 on any prefix of a valid halting TM trace. -/
theorem eval_layers_1_to_6 {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    (hv : ValidTrace tm input output T) (hS : S ≤ (fullTrace tm input output T).length) :
    let X₀ : Fin S → Fin (simDim tm) → ℝ :=
      fun j ↦ simEmbed tm (traceTok tm input output T j.val)
    let X₆ := [tmLayer1 tm, tmLayer2 tm, tmLayer3 tm, tmLayer4 tm, tmLayer5 tm, tmLayer6 tm].foldl
      (fun X L ↦ L.apply X) X₀
    StateAfterL6 tm input output T X₆ := by
  exact eval_layer6 hv hS (eval_layers_1_to_5 hv hS)

end Layer6

end Papers.arxiv_2605_20531
