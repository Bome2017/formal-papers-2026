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

public import Papers.arxiv_2605_20531.Transformer
public import Papers.arxiv_2605_20531.TuringTrace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual Stream Layout, Matrix Helpers, and Layers 1–5 of the TM Simulator

This module defines the write-once residual stream layout `SimSlot`, the token embedding table
`simEmbed`, reusable projected pre-norm matrix/MLP builders, and Layers 1–5 of the fixed-size
decoder-only projected pre-norm Transformer simulating a `Cslib.Turing.SingleTapeTM`.

## Main definitions

- `SimSlot`, `simDim`, `simSlotFin`: write-once residual coordinates for TM simulation.
- `simEmbed`: token embedding table mapping `SimVocab Symbol tm.State` into `ℝ^d`.
- `matOf`, `balancedProj`, `phiNormFF`, `signBitFF`: matrix and pre-norm block constructors.
- `tmLayer1` .. `tmLayer5`: uniform strict causal prefix-sum attention and spherical integer
  embeddings `phiSame`, `phiLeft`, `phiRight`, `phiIn`, plus position-1 detector `isPosOne`.
- `StateAfterL5`: exact residual-stream invariant after Layers 1–5.

## Main results

- `eval_layers_1_to_5`: exact evaluation of `[tmLayer1, ..., tmLayer5]` on any valid TM trace
  prefix.
-/

public section

namespace Papers.arxiv_2605_20531

open scoped BigOperators
open Cslib.Turing

/-- Write-once residual stream slot coordinates for simulating a `SingleTapeTM`. -/
inductive SimSlot (Symbol State : Type) where
  | constOne
  | isBOS
  | isInSym
  | isStepTok
  | isOutSym
  | isEOS
  | isWrite
  | isMoveLeft
  | isMoveStay
  | isMoveRight
  | curState (q : Option State)
  | oldSym (a : Option Symbol)
  | newSym (a : Option Symbol)
  | avgBOS
  | avgIn
  | avgDelta
  | phiSame (c : Fin 2)
  | phiLeft (c : Fin 2)
  | phiRight (c : Fin 2)
  | phiIn (c : Fin 2)
  | isPosOne
  | keyPhi (c : Fin 2)
  | queryPhi (c : Fin 2)
  | attPhi (c : Fin 2)
  | attDelta (a : Option Symbol)
  | mismatchNorm
  | matchBit
  | rawSym (a : Symbol)
  | scaledSym (a : Option Symbol)
  | attSym (a : Option Symbol)
  | trueSym (a : Option Symbol)
  | outLogit (v : SimVocab Symbol State)
deriving DecidableEq

/-- Explicit equivalence witnessing finiteness of `SimSlot Symbol State`. -/
def simSlotEquiv (Symbol State : Type) :
    SimSlot Symbol State ≃
      Fin 16 ⊕ (Fin 7 × Fin 2) ⊕ Option State ⊕ (Fin 6 × Option Symbol) ⊕ Symbol ⊕
        SimVocab Symbol State where
  toFun
    | .constOne => .inl 0
    | .isBOS => .inl 1
    | .isInSym => .inl 2
    | .isStepTok => .inl 3
    | .isOutSym => .inl 4
    | .isEOS => .inl 5
    | .isWrite => .inl 6
    | .isMoveLeft => .inl 7
    | .isMoveStay => .inl 8
    | .isMoveRight => .inl 9
    | .avgBOS => .inl 10
    | .avgIn => .inl 11
    | .avgDelta => .inl 12
    | .isPosOne => .inl 13
    | .mismatchNorm => .inl 14
    | .matchBit => .inl 15
    | .phiSame c => .inr (.inl (0, c))
    | .phiLeft c => .inr (.inl (1, c))
    | .phiRight c => .inr (.inl (2, c))
    | .phiIn c => .inr (.inl (3, c))
    | .keyPhi c => .inr (.inl (4, c))
    | .queryPhi c => .inr (.inl (5, c))
    | .attPhi c => .inr (.inl (6, c))
    | .curState q => .inr (.inr (.inl q))
    | .oldSym a => .inr (.inr (.inr (.inl (0, a))))
    | .newSym a => .inr (.inr (.inr (.inl (1, a))))
    | .attDelta a => .inr (.inr (.inr (.inl (2, a))))
    | .scaledSym a => .inr (.inr (.inr (.inl (3, a))))
    | .attSym a => .inr (.inr (.inr (.inl (4, a))))
    | .trueSym a => .inr (.inr (.inr (.inl (5, a))))
    | .rawSym s => .inr (.inr (.inr (.inr (.inl s))))
    | .outLogit v => .inr (.inr (.inr (.inr (.inr v))))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .constOne
      | 1 => .isBOS
      | 2 => .isInSym
      | 3 => .isStepTok
      | 4 => .isOutSym
      | 5 => .isEOS
      | 6 => .isWrite
      | 7 => .isMoveLeft
      | 8 => .isMoveStay
      | 9 => .isMoveRight
      | 10 => .avgBOS
      | 11 => .avgIn
      | 12 => .avgDelta
      | 13 => .isPosOne
      | 14 => .mismatchNorm
      | _ => .matchBit
    | .inr (.inl (j, c)) =>
      match j.val with
      | 0 => .phiSame c
      | 1 => .phiLeft c
      | 2 => .phiRight c
      | 3 => .phiIn c
      | 4 => .keyPhi c
      | 5 => .queryPhi c
      | _ => .attPhi c
    | .inr (.inr (.inl q)) => .curState q
    | .inr (.inr (.inr (.inl (k, a)))) =>
      match k.val with
      | 0 => .oldSym a
      | 1 => .newSym a
      | 2 => .attDelta a
      | 3 => .scaledSym a
      | 4 => .attSym a
      | _ => .trueSym a
    | .inr (.inr (.inr (.inr (.inl s)))) => .rawSym s
    | .inr (.inr (.inr (.inr (.inr v)))) => .outLogit v
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | ⟨j, c⟩ | q | ⟨k, a⟩ | s | v
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · rfl
    · fin_cases k <;> rfl
    · rfl
    · rfl

instance instFintypeSimSlot {Symbol State : Type} [Fintype Symbol] [Fintype State] :
    Fintype (SimSlot Symbol State) :=
  Fintype.ofEquiv _ (simSlotEquiv Symbol State).symm

section MatrixHelpers

/-- Build a matrix indexed by `Fin m × Fin n` from typed row/column index equivalences. -/
def matOf {R C : Type*} {m n : ℕ} (eR : R ≃ Fin m) (eC : C ≃ Fin n)
    (f : R → C → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ f (eR.symm i) (eC.symm j)

lemma matOf_mulVec {R C : Type*} [Fintype C] {m n : ℕ}
    (eR : R ≃ Fin m) (eC : C ≃ Fin n) (f : R → C → ℝ) (v : Fin n → ℝ) (r : R) :
    (matOf eR eC f).mulVec v (eR r) = ∑ c : C, f r c * v (eC c) := by
  simp only [Matrix.mulVec, dotProduct, matOf, Matrix.of_apply, Equiv.symm_apply_apply]
  exact (Fintype.sum_equiv eC _ _ fun c ↦ by simp).symm

/-- Build a balanced `(u, -u)` projection matrix indexed by `e : ι ⊕ ι ≃ Fin m`. -/
def balancedProj {ι C : Type*} {m n : ℕ} (e : ι ⊕ ι ≃ Fin m) (eC : C ≃ Fin n)
    (g : ι → C → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  matOf e eC fun p c ↦
    match p with
    | .inl x => g x c
    | .inr x => -g x c

lemma balancedProj_mulVec {ι C : Type*} [Fintype C] {m n : ℕ}
    (e : ι ⊕ ι ≃ Fin m) (eC : C ≃ Fin n) (g : ι → C → ℝ) (v : Fin n → ℝ) :
    (balancedProj e eC g).mulVec v =
      balancedOfEquiv e (fun x ↦ ∑ c : C, g x c * v (eC c)) := by
  ext i
  obtain ⟨p, rfl⟩ := e.surjective i
  rw [balancedProj, matOf_mulVec]
  cases p with
  | inl x =>
    rw [balancedOfEquiv_inl]
  | inr x =>
    simp [balancedOfEquiv_inr, Finset.sum_neg_distrib]

lemma scale_mul_layerNorm_balanced {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (e : ι ⊕ ι ≃ Fin m) {u : ι → ℝ} {S : ℝ}
    (hS : 0 < S) (hsum : ∑ x : ι, (u x) ^ 2 = S) (x : ι) :
    Real.sqrt (S / (Fintype.card ι : ℝ)) * layerNorm (balancedOfEquiv e u) (e (.inl x)) = u x := by
  have hpos : 0 < ∑ y : ι, (u y) ^ 2 := hsum.symm ▸ hS
  rw [layerNorm_balancedOfEquiv_inl e hpos, hsum]
  have hden : 0 < Real.sqrt (S / (Fintype.card ι : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hS (Nat.cast_pos.mpr Fintype.card_pos))
  exact mul_div_cancel₀ (u x) (ne_of_gt hden)

/-- A Transformer layer with zero attention heads (pure projected pre-norm ReLU MLP). -/
def mlpOnlyLayer {d dNorm dFF : ℕ} (ff : FeedForwardBlock d dNorm dFF) :
    TransformerLayer d where
  numHeads := 0
  dAttnNorm := 0
  dHead := 0
  heads := Fin.elim0
  dFFNorm := dNorm
  dFF := dFF
  ff := ff

lemma mlpOnlyLayer_apply {d dNorm dFF S : ℕ}
    (ff : FeedForwardBlock d dNorm dFF) (X : Fin S → Fin d → ℝ) (i : Fin S) :
    (mlpOnlyLayer ff).apply X i = X i + ff.apply (X i) := by
  have hsum : ∑ h : Fin (mlpOnlyLayer ff).numHeads, ((mlpOnlyLayer ff).heads h).apply X i = 0 :=
    Fin.sum_univ_zero _
  rw [TransformerLayer.apply_eq, hsum, add_zero]
  rfl

/-- A Transformer layer with a single strict causal attention head and a feed-forward block. -/
def singleHeadLayer {d dAttnNorm dHead dFFNorm dFF : ℕ}
    (head : AttentionHead d dAttnNorm dHead) (ff : FeedForwardBlock d dFFNorm dFF) :
    TransformerLayer d where
  numHeads := 1
  dAttnNorm := dAttnNorm
  dHead := dHead
  heads := fun _ ↦ head
  dFFNorm := dFFNorm
  dFF := dFF
  ff := ff

lemma singleHeadLayer_apply {d dAttnNorm dHead dFFNorm dFF S : ℕ}
    (head : AttentionHead d dAttnNorm dHead) (ff : FeedForwardBlock d dFFNorm dFF)
    (X : Fin S → Fin d → ℝ) (i : Fin S) :
    (singleHeadLayer head ff).apply X i =
      (X i + head.apply X i) + ff.apply (X i + head.apply X i) := by
  have hsum :
      ∑ h : Fin (singleHeadLayer head ff).numHeads,
        ((singleHeadLayer head ff).heads h).apply X i = head.apply X i :=
    Fin.sum_univ_one _
  rw [TransformerLayer.apply_eq, hsum]
  rfl

/-- Equivalence `ι ⊕ ι ≃ Fin (2 * Fintype.card ι)`. -/
noncomputable def doubleEquiv (ι : Type*) [Fintype ι] : ι ⊕ ι ≃ Fin (2 * Fintype.card ι) :=
  (Fintype.equivFin (ι ⊕ ι)).trans (finCongr (by simp [Fintype.card_sum]; omega))

end MatrixHelpers

section SimulatorConstruction

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Fixed residual dimension for simulating `tm`. -/
def simDim (tm : SingleTapeTM Symbol) : ℕ :=
  Fintype.card (SimSlot Symbol tm.State)

/-- Canonical equivalence between `SimSlot Symbol tm.State` and `Fin (simDim tm)`. -/
noncomputable def simSlotFin (tm : SingleTapeTM Symbol) :
    SimSlot Symbol tm.State ≃ Fin (simDim tm) :=
  Fintype.equivFin (SimSlot Symbol tm.State)

/-- Indicator `1` on a single slot `s`, `0` elsewhere. -/
def slotInd {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (s c : SimSlot Symbol State) : ℝ :=
  if c = s then 1 else 0

/-- Signed bit `2 * s - constOne` expressed as a linear functional on `SimSlot`. -/
def signedBitFunctional {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (s c : SimSlot Symbol State) : ℝ :=
  2 * slotInd s c - slotInd .constOne c

omit [Inhabited Symbol] in
lemma sum_slotInd {State : Type} [Fintype State] [DecidableEq Symbol] [DecidableEq State]
    (s : SimSlot Symbol State) (f : SimSlot Symbol State → ℝ) :
    ∑ c : SimSlot Symbol State, slotInd s c * f c = f s := by
  simp [slotInd]

omit [Inhabited Symbol] in
lemma sum_signedBitFunctional {State : Type} [Fintype State] [DecidableEq Symbol]
    [DecidableEq State] (s : SimSlot Symbol State) (f : SimSlot Symbol State → ℝ) :
    ∑ c : SimSlot Symbol State, signedBitFunctional s c * f c = 2 * f s - f .constOne := by
  simp only [signedBitFunctional, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_slotInd]

/-- Token embedding table mapping each `SimVocab` token to its write-once initial slots. -/
noncomputable def simEmbed (tm : SingleTapeTM Symbol)
    (tok : SimVocab Symbol tm.State) : Fin (simDim tm) → ℝ := by
  classical
  exact fun i ↦
    match (simSlotFin tm).symm i with
    | .constOne => 1
    | .isBOS => if tokIsBos tok then 1 else 0
    | .isInSym => if tokIsInSym tok then 1 else 0
    | .isStepTok => if tokIsStepTok tok then 1 else 0
    | .isOutSym => if tokIsOutSym tok then 1 else 0
    | .isEOS => if tokIsEos tok then 1 else 0
    | .isWrite => if tokIsWrite tok then 1 else 0
    | .isMoveLeft => if tokIsStepTok tok && decide (tokDelta tm tok = -1) then 1 else 0
    | .isMoveStay => if tokIsStepTok tok && decide (tokDelta tm tok = 0) then 1 else 0
    | .isMoveRight =>
        if (tokIsStepTok tok && decide (tokDelta tm tok = 1)) || tokIsOutSym tok then 1 else 0
    | .curState q => if tokNextState tm tok = q then 1 else 0
    | .oldSym a => optSymOneHot (tokOldSym tok) a
    | .newSym a => optSymOneHot (tokNewSym tm tok) a
    | _ => 0

/-- Reusable projected pre-norm MLP computing `phiVec` from two linear functionals `row0, row1`
(representing `x / k` and `1 / k`), writing the result into slots `out 0`, `out 1`. -/
noncomputable def phiNormFF (tm : SingleTapeTM Symbol)
    (row0 row1 : SimSlot Symbol tm.State → ℝ) (out : Fin 2 → SimSlot Symbol tm.State) :
    FeedForwardBlock (simDim tm) 4 4 := by
  classical
  let eSlot := simSlotFin tm
  let e4 : Fin 4 ≃ Fin 4 := Equiv.refl _
  let s2 := (1 : ℝ) / Real.sqrt 2
  refine
    { proj := matOf e4 eSlot fun r c ↦
        match r with
        | ⟨0, _⟩ => row0 c
        | ⟨1, _⟩ => row1 c
        | ⟨2, _⟩ => -row0 c
        | ⟨3, _⟩ => -row1 c
      w1 := matOf e4 e4 fun h r ↦
        match h.val, r.val with
        | 0, 0 => s2
        | 1, 0 => -s2
        | 2, 1 => s2
        | 3, 1 => -s2
        | _, _ => 0
      b1 := 0
      w2 := matOf eSlot e4 fun slot h ↦
        match h.val with
        | 0 => if slot = out 0 then 1 else 0
        | 1 => if slot = out 0 then -1 else 0
        | 2 => if slot = out 1 then 1 else 0
        | _ => if slot = out 1 then -1 else 0
      b2 := 0 }

lemma phiNormFF_apply_zero (tm : SingleTapeTM Symbol)
    (row0 row1 : SimSlot Symbol tm.State → ℝ) (out : Fin 2 → SimSlot Symbol tm.State)
    (v : Fin (simDim tm) → ℝ)
    (h0 : ∑ c, row0 c * v (simSlotFin tm c) = 0)
    (h1 : ∑ c, row1 c * v (simSlotFin tm c) = 0) :
    (phiNormFF tm row0 row1 out).apply v = 0 := by
  classical
  have hproj : (phiNormFF tm row0 row1 out).proj.mulVec v = 0 := by
    ext i
    have hmul := matOf_mulVec (Equiv.refl (Fin 4)) (simSlotFin tm)
      (fun r c ↦ match r with
        | ⟨0, _⟩ => row0 c | ⟨1, _⟩ => row1 c | ⟨2, _⟩ => -row0 c | ⟨3, _⟩ => -row1 c) v i
    simp only [phiNormFF, Equiv.refl_apply] at hmul ⊢
    rw [hmul]
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simp [Finset.sum_neg_distrib, h0]
    · simp [Finset.sum_neg_distrib, h1]
  rw [FeedForwardBlock.apply_eq, hproj, layerNorm_zero, Matrix.mulVec_zero, zero_add]
  have hb1 : (phiNormFF tm row0 row1 out).b1 = 0 := rfl
  have hb2 : (phiNormFF tm row0 row1 out).b2 = 0 := rfl
  rw [hb1, hb2, reluVec_zero, Matrix.mulVec_zero, add_zero]

lemma phiNormFF_apply_scaled (tm : SingleTapeTM Symbol)
    (row0 row1 : SimSlot Symbol tm.State → ℝ) (out : Fin 2 → SimSlot Symbol tm.State)
    (hout : out 0 ≠ out 1) (v : Fin (simDim tm) → ℝ) {k : ℕ} (hk : 0 < k) (x : ℤ)
    (h0 : ∑ c, row0 c * v (simSlotFin tm c) = (x : ℝ) / (k : ℝ))
    (h1 : ∑ c, row1 c * v (simSlotFin tm c) = 1 / (k : ℝ)) :
    (phiNormFF tm row0 row1 out).apply v (simSlotFin tm (out 0)) = phiVec x 0 ∧
    (phiNormFF tm row0 row1 out).apply v (simSlotFin tm (out 1)) = phiVec x 1 ∧
    ∀ s, s ≠ out 0 → s ≠ out 1 → (phiNormFF tm row0 row1 out).apply v (simSlotFin tm s) = 0 := by
  classical
  let e4 : Fin 4 ≃ Fin 4 := Equiv.refl _
  let vec : Fin 4 → ℝ := ![(x : ℝ) / (k : ℝ), 1 / (k : ℝ), -((x : ℝ) / (k : ℝ)), -(1 / (k : ℝ))]
  have hproj : (phiNormFF tm row0 row1 out).proj.mulVec v = vec := by
    ext i
    have hmul := matOf_mulVec e4 (simSlotFin tm)
      (fun r c ↦ match r with
        | ⟨0, _⟩ => row0 c | ⟨1, _⟩ => row1 c | ⟨2, _⟩ => -row0 c | ⟨3, _⟩ => -row1 c) v i
    simp only [phiNormFF, e4, Equiv.refl_apply] at hmul ⊢
    rw [hmul]
    fin_cases i
    · simpa [vec] using h0
    · simpa [vec] using h1
    · simp [vec, Finset.sum_neg_distrib, h0]
    · simp [vec, Finset.sum_neg_distrib, h1]
  obtain ⟨hln0, hln1⟩ := layerNorm_phi_scaled hk x
  have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hw1 : (phiNormFF tm row0 row1 out).w1.mulVec (layerNorm vec) =
      ![phiVec x 0, -phiVec x 0, phiVec x 1, -phiVec x 1] := by
    ext h
    simp only [phiNormFF, Matrix.mulVec, dotProduct, matOf, Matrix.of_apply, Equiv.refl_symm,
      Equiv.refl_apply, Fin.sum_univ_four]
    fin_cases h
    · simp only [Fin.zero_eta, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        zero_mul, add_zero, Matrix.cons_val_zero, vec]
      rw [hln0]; field_simp [hsqrt2]
    · simp only [Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        zero_mul, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero, vec]
      rw [hln0]; field_simp [hsqrt2]
    · simp only [Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        zero_mul, zero_add, add_zero, Matrix.cons_val, vec]
      rw [hln1]; field_simp [hsqrt2]
    · simp only [Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        zero_mul, zero_add, add_zero, Matrix.cons_val, vec]
      rw [hln1]; field_simp [hsqrt2]
  have hslot : ∀ s, (phiNormFF tm row0 row1 out).apply v (simSlotFin tm s) =
      if s = out 0 then phiVec x 0 else if s = out 1 then phiVec x 1 else 0 := by
    intro s
    rw [FeedForwardBlock.apply_eq, hproj, hw1]
    have hb1 : (phiNormFF tm row0 row1 out).b1 = 0 := rfl
    have hb2 : (phiNormFF tm row0 row1 out).b2 = 0 := rfl
    rw [hb1, hb2, add_zero, add_zero]
    simp only [phiNormFF, matOf_mulVec, Equiv.refl_apply, Fin.sum_univ_four, reluVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    by_cases hs0 : s = out 0
    · subst hs0
      simp only [↓reduceIte, hout, one_mul, neg_mul, zero_mul, add_zero]
      simpa [sub_eq_add_neg] using relu_sub_relu_neg (phiVec x 0)
    · by_cases hs1 : s = out 1
      · subst hs1
        simp only [hs0, ↓reduceIte, one_mul, neg_mul, zero_mul, zero_add]
        simpa [sub_eq_add_neg] using relu_sub_relu_neg (phiVec x 1)
      · simp [hs0, hs1]
  refine ⟨by simp [hslot], by simp [hslot, Ne.symm hout], fun s h0' h1' ↦ by simp [hslot, h0', h1']⟩

/-- Reusable projected pre-norm MLP computing the step indicator `1_{f(v) > 0}` from `(f(v), -f(v))`
and writing it into slot `out`. -/
noncomputable def signBitFF (tm : SingleTapeTM Symbol)
    (f : SimSlot Symbol tm.State → ℝ) (out : SimSlot Symbol tm.State) :
    FeedForwardBlock (simDim tm) 2 1 := by
  classical
  let eSlot := simSlotFin tm
  let e2 : Fin 2 ≃ Fin 2 := Equiv.refl _
  let e1 : Fin 1 ≃ Fin 1 := Equiv.refl _
  refine
    { proj := matOf e2 eSlot fun r c ↦ match r with | ⟨0, _⟩ => f c | ⟨1, _⟩ => -f c
      w1 := matOf e1 e2 fun _ r ↦ match r with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
      b1 := 0
      w2 := matOf eSlot e1 fun slot _ ↦ if slot = out then 1 else 0
      b2 := 0 }

lemma signBitFF_apply_pos (tm : SingleTapeTM Symbol)
    (f : SimSlot Symbol tm.State → ℝ) (out : SimSlot Symbol tm.State)
    (v : Fin (simDim tm) → ℝ) {a : ℝ} (ha : 0 < a)
    (hf : ∑ c, f c * v (simSlotFin tm c) = a) :
    (signBitFF tm f out).apply v (simSlotFin tm out) = 1 ∧
    ∀ s, s ≠ out → (signBitFF tm f out).apply v (simSlotFin tm s) = 0 := by
  classical
  have hproj : (signBitFF tm f out).proj.mulVec v = ![a, -a] := by
    ext i
    have hmul := matOf_mulVec (Equiv.refl (Fin 2)) (simSlotFin tm)
      (fun r c ↦ match r with | ⟨0, _⟩ => f c | ⟨1, _⟩ => -f c) v i
    simp only [signBitFF, Equiv.refl_apply] at hmul ⊢
    rw [hmul]
    fin_cases i
    · simpa using hf
    · simp [Finset.sum_neg_distrib, hf]
  have hw1 : (signBitFF tm f out).w1.mulVec ![1, -1] = ![1] := by
    ext i
    fin_cases i
    simp [signBitFF, Matrix.mulVec, dotProduct, matOf, Fin.sum_univ_two]
  have hslot : ∀ s, (signBitFF tm f out).apply v (simSlotFin tm s) = if s = out then 1 else 0 := by
    intro s
    rw [FeedForwardBlock.apply_eq, hproj, layerNorm_sign_pos ha]
    have hb1 : (signBitFF tm f out).b1 = 0 := rfl
    have hb2 : (signBitFF tm f out).b2 = 0 := rfl
    rw [hb1, hb2, add_zero, add_zero, hw1]
    simp [signBitFF, matOf_mulVec, reluVec_apply, relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  exact ⟨by simp [hslot], fun s hs ↦ by simp [hslot, hs]⟩

lemma signBitFF_apply_neg (tm : SingleTapeTM Symbol)
    (f : SimSlot Symbol tm.State → ℝ) (out : SimSlot Symbol tm.State)
    (v : Fin (simDim tm) → ℝ) {a : ℝ} (ha : a < 0)
    (hf : ∑ c, f c * v (simSlotFin tm c) = a) (s : SimSlot Symbol tm.State) :
    (signBitFF tm f out).apply v (simSlotFin tm s) = 0 := by
  classical
  have hproj : (signBitFF tm f out).proj.mulVec v = ![a, -a] := by
    ext i
    have hmul := matOf_mulVec (Equiv.refl (Fin 2)) (simSlotFin tm)
      (fun r c ↦ match r with | ⟨0, _⟩ => f c | ⟨1, _⟩ => -f c) v i
    simp only [signBitFF, Equiv.refl_apply] at hmul ⊢
    rw [hmul]
    fin_cases i
    · simpa using hf
    · simp [Finset.sum_neg_distrib, hf]
  rw [FeedForwardBlock.apply_eq, hproj, layerNorm_sign_neg ha]
  have hb1 : (signBitFF tm f out).b1 = 0 := rfl
  have hb2 : (signBitFF tm f out).b2 = 0 := rfl
  rw [hb1, hb2, add_zero, add_zero]
  have hw1 : (signBitFF tm f out).w1.mulVec ![-1, 1] = ![-1] := by
    ext i
    fin_cases i
    simp [signBitFF, Matrix.mulVec, dotProduct, matOf, Fin.sum_univ_two]
  rw [hw1]
  simp [signBitFF, matOf_mulVec, reluVec_apply, relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

/-- Layer 1 uniform strict causal attention head: computes `(avgBOS, avgIn, avgDelta)`. -/
noncomputable def layer1Head (tm : SingleTapeTM Symbol) :
    AttentionHead (simDim tm) (2 * Fintype.card (Fin 5)) 3 := by
  classical
  let eSlot := simSlotFin tm
  let e5 := doubleEquiv (Fin 5)
  let e3 : Fin 3 ≃ Fin 3 := Equiv.refl _
  let g : Fin 5 → SimSlot Symbol tm.State → ℝ
    | ⟨0, _⟩ => signedBitFunctional .isBOS
    | ⟨1, _⟩ => signedBitFunctional .isInSym
    | ⟨2, _⟩ => signedBitFunctional .isMoveRight
    | ⟨3, _⟩ => signedBitFunctional .isMoveLeft
    | ⟨4, _⟩ => slotInd .constOne
  refine
    { proj := balancedProj e5 eSlot g
      wQ := 0
      wK := 0
      wV := matOf e3 e5 fun r p ↦
        match p with
        | .inl q =>
          if r = 0 then (if q = 0 ∨ q = 4 then (1 : ℝ) / 2 else 0)
          else if r = 1 then (if q = 1 ∨ q = 4 then (1 : ℝ) / 2 else 0)
          else (if q = 2 then (1 : ℝ) / 2 else if q = 3 then -((1 : ℝ) / 2) else 0)
        | .inr _ => 0
      wO := matOf eSlot e3 fun slot r ↦
        if r = 0 then (if slot = .avgBOS then 1 else 0)
        else if r = 1 then (if slot = .avgIn then 1 else 0)
        else (if slot = .avgDelta then 1 else 0) }

/-- Layer 1: uniform strict causal attention + `phiSame = φ(headBefore)`. -/
noncomputable def tmLayer1 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  exact singleHeadLayer (layer1Head tm)
    (phiNormFF tm (slotInd .avgDelta) (slotInd .avgBOS) SimSlot.phiSame)

/-- Layer 2: `phiLeft = φ(headBefore - 1)`. -/
noncomputable def tmLayer2 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  exact mlpOnlyLayer
    (phiNormFF tm (fun c ↦ slotInd .avgDelta c - slotInd .avgBOS c)
      (slotInd .avgBOS) SimSlot.phiLeft)

/-- Layer 3: `phiRight = φ(headBefore + 1)`. -/
noncomputable def tmLayer3 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  exact mlpOnlyLayer
    (phiNormFF tm (fun c ↦ slotInd .avgDelta c + slotInd .avgBOS c)
      (slotInd .avgBOS) SimSlot.phiRight)

/-- Layer 4: `phiIn = φ(inCount)`. -/
noncomputable def tmLayer4 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  exact mlpOnlyLayer
    (phiNormFF tm (slotInd .avgIn) (slotInd .avgBOS) SimSlot.phiIn)

/-- Layer 5: `isPosOne = 1_{avgBOS > 3/4}` (`1` iff position `i = 1`). -/
noncomputable def tmLayer5 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  exact mlpOnlyLayer
    (signBitFF tm (fun c ↦ slotInd .avgBOS c - (3 / 4 : ℝ) * slotInd .constOne c) .isPosOne)

/-- Exact residual stream specification after Layers 1 through 5 on a valid TM trace prefix. -/
structure StateAfterL5 (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ)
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
  isMoveLeft (i : Fin S) :
    X i (simSlotFin tm .isMoveLeft) =
      if tokIsStepTok (traceTok tm input output T i.val) &&
          decide (tokDelta tm (traceTok tm input output T i.val) = -1) then 1 else 0
  isMoveStay (i : Fin S) :
    X i (simSlotFin tm .isMoveStay) =
      if tokIsStepTok (traceTok tm input output T i.val) &&
          decide (tokDelta tm (traceTok tm input output T i.val) = 0) then 1 else 0
  isMoveRight (i : Fin S) :
    X i (simSlotFin tm .isMoveRight) =
      if (tokIsStepTok (traceTok tm input output T i.val) &&
          decide (tokDelta tm (traceTok tm input output T i.val) = 1)) ||
          tokIsOutSym (traceTok tm input output T i.val) then 1 else 0
  curState (i : Fin S) (q : Option tm.State) :
    X i (simSlotFin tm (.curState q)) =
      by classical exact if tokNextState tm (traceTok tm input output T i.val) = q then 1 else 0
  oldSym (i : Fin S) (a : Option Symbol) :
    X i (simSlotFin tm (.oldSym a)) = optSymOneHot (tokOldSym (traceTok tm input output T i.val)) a
  newSym (i : Fin S) (a : Option Symbol) :
    X i (simSlotFin tm (.newSym a)) =
      optSymOneHot (tokNewSym tm (traceTok tm input output T i.val)) a
  phiSame (i : Fin S) (c : Fin 2) :
    X i (simSlotFin tm (.phiSame c)) =
      if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val) c
  phiLeft (i : Fin S) (c : Fin 2) :
    X i (simSlotFin tm (.phiLeft c)) =
      if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val - 1) c
  phiRight (i : Fin S) (c : Fin 2) :
    X i (simSlotFin tm (.phiRight c)) =
      if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val + 1) c
  phiIn (i : Fin S) (c : Fin 2) :
    X i (simSlotFin tm (.phiIn c)) =
      if i.val = 0 then 0 else phiVec ((min (i.val - 1) input.length : ℕ) : ℤ) c
  isPosOne (i : Fin S) :
    X i (simSlotFin tm .isPosOne) = if i.val = 1 then 1 else 0
  keyPhi_zero (i : Fin S) (c : Fin 2) : X i (simSlotFin tm (.keyPhi c)) = 0
  queryPhi_zero (i : Fin S) (c : Fin 2) : X i (simSlotFin tm (.queryPhi c)) = 0
  attPhi_zero (i : Fin S) (c : Fin 2) : X i (simSlotFin tm (.attPhi c)) = 0
  attDelta_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.attDelta a)) = 0
  mismatchNorm_zero (i : Fin S) : X i (simSlotFin tm .mismatchNorm) = 0
  matchBit_zero (i : Fin S) : X i (simSlotFin tm .matchBit) = 0
  rawSym_zero (i : Fin S) (a : Symbol) : X i (simSlotFin tm (.rawSym a)) = 0
  scaledSym_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.scaledSym a)) = 0
  attSym_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.attSym a)) = 0
  trueSym_zero (i : Fin S) (a : Option Symbol) : X i (simSlotFin tm (.trueSym a)) = 0
  outLogit_zero (i : Fin S) (v : SimVocab Symbol tm.State) : X i (simSlotFin tm (.outLogit v)) = 0

private lemma sum_strictPast_eq_range {S : ℕ} (i : Fin S) (f : ℕ → ℝ) :
    ∑ j ∈ strictPast i, f j.val = ∑ k ∈ Finset.range i.val, f k := by
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (mem_strictPast.mp hj)
  · intro a _ b _ hab; exact Fin.ext hab
  · intro k hk
    have hklt : k < i.val := Finset.mem_range.mp hk
    exact ⟨⟨k, Nat.lt_trans hklt i.isLt⟩, mem_strictPast.mpr hklt, rfl⟩
  · intro _ _; rfl

private lemma simEmbed_moveRight_sub_moveLeft (tm : SingleTapeTM Symbol)
    (tok : SimVocab Symbol tm.State) :
    simEmbed tm tok (simSlotFin tm .isMoveRight) - simEmbed tm tok (simSlotFin tm .isMoveLeft) =
      (tokDelta tm tok : ℝ) := by
  classical
  simp only [simEmbed, Equiv.symm_apply_apply]
  cases tok with
  | bos | inSym _ | eos => simp
  | outSym _ => simp
  | stepTok q a =>
    simp only [tokIsStepTok_stepTok, tokIsOutSym_stepTok, Bool.true_and, Bool.or_false,
      tokDelta_stepTok]
    cases (tm.tr q a).1.movement with
    | none => simp
    | some d => cases d <;> simp

private lemma layer1Head_apply_trace {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T S : ℕ} (hv : ValidTrace tm input output T) (hS : S ≤ (fullTrace tm input output T).length)
    (i : Fin S) :
    let X₀ : Fin S → Fin (simDim tm) → ℝ :=
      fun j ↦ simEmbed tm (traceTok tm input output T j.val)
    (layer1Head tm).apply X₀ i (simSlotFin tm .avgBOS) =
      (if i.val = 0 then 0 else 1 / (i.val : ℝ)) ∧
    (layer1Head tm).apply X₀ i (simSlotFin tm .avgIn) =
      (if i.val = 0 then 0 else ((min (i.val - 1) input.length : ℕ) : ℝ) / (i.val : ℝ)) ∧
    (layer1Head tm).apply X₀ i (simSlotFin tm .avgDelta) =
      (if i.val = 0 then 0 else (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ)) ∧
    ∀ s, s ≠ .avgBOS → s ≠ .avgIn → s ≠ .avgDelta →
      (layer1Head tm).apply X₀ i (simSlotFin tm s) = 0 := by
  classical
  intro X₀
  by_cases hi0 : i.val = 0
  · have hz := (layer1Head tm).apply_zero X₀ hi0
    simp [hz, hi0]
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hQ : (layer1Head tm).wQ = 0 := rfl
    have hunif := (layer1Head tm).apply_uniform X₀ hipos hQ
    have hval : ∀ j : Fin S,
        (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 0 =
          (if tokIsBos (traceTok tm input output T j.val) then 1 else 0) ∧
        (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 1 =
          (if tokIsInSym (traceTok tm input output T j.val) then 1 else 0) ∧
        (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 2 =
          (tokDelta tm (traceTok tm input output T j.val) : ℝ) := by
      intro j
      set tok := traceTok tm input output T j.val
      let e5 := doubleEquiv (Fin 5)
      let g : Fin 5 → SimSlot Symbol tm.State → ℝ
        | ⟨0, _⟩ => signedBitFunctional .isBOS
        | ⟨1, _⟩ => signedBitFunctional .isInSym
        | ⟨2, _⟩ => signedBitFunctional .isMoveRight
        | ⟨3, _⟩ => signedBitFunctional .isMoveLeft
        | ⟨4, _⟩ => slotInd .constOne
      let u : Fin 5 → ℝ := fun r ↦ ∑ c, g r c * X₀ j (simSlotFin tm c)
      have hu : ∀ r : Fin 5, u r =
          match r with
          | ⟨0, _⟩ => 2 * simEmbed tm tok (simSlotFin tm .isBOS) - 1
          | ⟨1, _⟩ => 2 * simEmbed tm tok (simSlotFin tm .isInSym) - 1
          | ⟨2, _⟩ => 2 * simEmbed tm tok (simSlotFin tm .isMoveRight) - 1
          | ⟨3, _⟩ => 2 * simEmbed tm tok (simSlotFin tm .isMoveLeft) - 1
          | ⟨4, _⟩ => 1 := by
        intro r
        have h1 : X₀ j (simSlotFin tm .constOne) = 1 := by simp [X₀, simEmbed]
        fin_cases r <;> dsimp only [u, g]
        · simpa [X₀, tok, h1] using sum_signedBitFunctional .isBOS (fun c ↦ X₀ j (simSlotFin tm c))
        · simpa [X₀, tok, h1] using
            sum_signedBitFunctional .isInSym (fun c ↦ X₀ j (simSlotFin tm c))
        · simpa [X₀, tok, h1] using
            sum_signedBitFunctional .isMoveRight (fun c ↦ X₀ j (simSlotFin tm c))
        · simpa [X₀, tok, h1] using
            sum_signedBitFunctional .isMoveLeft (fun c ↦ X₀ j (simSlotFin tm c))
        · simpa [X₀, tok, h1] using sum_slotInd .constOne (fun c ↦ X₀ j (simSlotFin tm c))
      have hbitSq : ∀ b : Bool, (2 * (if b then (1 : ℝ) else 0) - 1) ^ 2 = 1 := by
        intro b; cases b <;> norm_num
      have hsq : ∑ r : Fin 5, (u r) ^ 2 = 5 := by
        rw [Fin.sum_univ_five]
        simp only [hu, simEmbed, Equiv.symm_apply_apply, hbitSq]
        norm_num
      have hnorm : ∀ r : Fin 5, (layer1Head tm).normed X₀ j (e5 (.inl r)) = u r := by
        intro r
        rw [AttentionHead.normed_eq]
        have hproj : (layer1Head tm).proj.mulVec (X₀ j) = balancedOfEquiv e5 u := by
          simpa [layer1Head, e5, g, u] using balancedProj_mulVec e5 (simSlotFin tm) g (X₀ j)
        rw [hproj]
        have hsc := scale_mul_layerNorm_balanced e5 (S := 5) (by norm_num) hsq r
        have hcard : (Fintype.card (Fin 5) : ℝ) = 5 := by simp
        rw [hcard, div_self (by norm_num : (5 : ℝ) ≠ 0), Real.sqrt_one, one_mul] at hsc
        exact hsc
      have hwV : ∀ r : Fin 3,
          (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) r =
            match r with
            | ⟨0, _⟩ => (1 / 2 : ℝ) * u 0 + (1 / 2 : ℝ) * u 4
            | ⟨1, _⟩ => (1 / 2 : ℝ) * u 1 + (1 / 2 : ℝ) * u 4
            | ⟨2, _⟩ => (1 / 2 : ℝ) * u 2 - (1 / 2 : ℝ) * u 3 := by
        intro r
        have hwV_eq : (layer1Head tm).wV = matOf (Equiv.refl (Fin 3)) e5
            (fun r p ↦ match p with
              | .inl q =>
                if r = 0 then (if q = 0 ∨ q = 4 then (1 : ℝ) / 2 else 0)
                else if r = 1 then (if q = 1 ∨ q = 4 then (1 : ℝ) / 2 else 0)
                else (if q = 2 then (1 : ℝ) / 2 else if q = 3 then -((1 : ℝ) / 2) else 0)
              | .inr _ => 0) := rfl
        rw [hwV_eq]
        have hmul := matOf_mulVec (Equiv.refl (Fin 3)) e5
          (fun r p ↦ match p with
            | .inl q =>
              if r = 0 then (if q = 0 ∨ q = 4 then (1 : ℝ) / 2 else 0)
              else if r = 1 then (if q = 1 ∨ q = 4 then (1 : ℝ) / 2 else 0)
              else (if q = 2 then (1 : ℝ) / 2 else if q = 3 then -((1 : ℝ) / 2) else 0)
            | .inr _ => 0) ((layer1Head tm).normed X₀ j) r
        simp only [Equiv.refl_apply] at hmul
        rw [hmul, Fintype.sum_sum_type]
        fin_cases r
        · simp [Fin.sum_univ_five, hnorm]
        · simp [Fin.sum_univ_five, hnorm]
        · simp [Fin.sum_univ_five, hnorm]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hwV 0, hu 0, hu 4]; simp only [simEmbed, Equiv.symm_apply_apply]; ring
      · rw [hwV 1, hu 1, hu 4]; simp only [simEmbed, Equiv.symm_apply_apply]; ring
      · rw [hwV 2, hu 2, hu 3]; linarith [simEmbed_moveRight_sub_moveLeft tm tok]
    have hilt : i.val < (fullTrace tm input output T).length := Nat.lt_of_lt_of_le i.isLt hS
    have havg0 :
        (∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 0) /
          (i.val : ℝ) = 1 / (i.val : ℝ) := by
      have hsum : ∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 0 =
          1 := by
        calc
          ∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 0
              = ∑ j ∈ strictPast i,
                  (if tokIsBos (traceTok tm input output T j.val) then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun j _ ↦ (hval j).1
          _ = ∑ k ∈ Finset.range i.val,
                  (if tokIsBos (traceTok tm input output T k) then (1 : ℝ) else 0) :=
                sum_strictPast_eq_range i
                  (fun k ↦ if tokIsBos (traceTok tm input output T k) then (1 : ℝ) else 0)
          _ = 1 := hv.sum_bos_range hipos hilt
      rw [hsum]
    have havg1 :
        (∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 1) /
          (i.val : ℝ) = ((min (i.val - 1) input.length : ℕ) : ℝ) / (i.val : ℝ) := by
      have hsum : ∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 1 =
          ((min (i.val - 1) input.length : ℕ) : ℝ) := by
        calc
          ∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 1
              = ∑ j ∈ strictPast i,
                  (if tokIsInSym (traceTok tm input output T j.val) then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun j _ ↦ (hval j).2.1
          _ = ∑ k ∈ Finset.range i.val,
                  (if tokIsInSym (traceTok tm input output T k) then (1 : ℝ) else 0) :=
                sum_strictPast_eq_range i
                  (fun k ↦ if tokIsInSym (traceTok tm input output T k) then (1 : ℝ) else 0)
          _ = ((min (i.val - 1) input.length : ℕ) : ℝ) :=
                hv.sum_inSym_range_general hipos hilt
      rw [hsum]
    have havg2 :
        (∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 2) /
          (i.val : ℝ) = (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ) := by
      have hsum : ∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 2 =
          (traceHeadBefore tm input T i.val : ℝ) := by
        calc
          ∑ j ∈ strictPast i, (layer1Head tm).wV.mulVec ((layer1Head tm).normed X₀ j) 2
              = ∑ j ∈ strictPast i, (tokDelta tm (traceTok tm input output T j.val) : ℝ) :=
                Finset.sum_congr rfl fun j _ ↦ (hval j).2.2
          _ = ∑ k ∈ Finset.range i.val, (tokDelta tm (traceTok tm input output T k) : ℝ) :=
                sum_strictPast_eq_range i
                  (fun k ↦ (tokDelta tm (traceTok tm input output T k) : ℝ))
          _ = (traceHeadBefore tm input T i.val : ℝ) := hv.sum_delta_range hilt
      rw [hsum]
    have hwO : ∀ s : SimSlot Symbol tm.State,
        (layer1Head tm).apply X₀ i (simSlotFin tm s) =
          if s = .avgBOS then 1 / (i.val : ℝ)
          else if s = .avgIn then ((min (i.val - 1) input.length : ℕ) : ℝ) / (i.val : ℝ)
          else if s = .avgDelta then (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ)
          else 0 := by
      intro s
      have hwO_eq : (layer1Head tm).wO = matOf (simSlotFin tm) (Equiv.refl (Fin 3))
          (fun slot r ↦
            if r = 0 then (if slot = .avgBOS then 1 else 0)
            else if r = 1 then (if slot = .avgIn then 1 else 0)
            else (if slot = .avgDelta then 1 else 0)) := rfl
      rw [hunif, hwO_eq, matOf_mulVec]
      simp only [Equiv.refl_apply, Fin.sum_univ_three]
      rw [havg0, havg1, havg2]
      by_cases h1 : s = .avgBOS
      · subst h1; simp
      · by_cases h2 : s = .avgIn
        · subst h2; simp [h1]
        · by_cases h3 : s = .avgDelta
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    refine ⟨by simp [hwO, hi0], by simp [hwO, hi0], by simp [hwO, hi0],
      fun s h1 h2 h3 ↦ by simp [hwO, h1, h2, h3]⟩

/-- Exact evaluation of Layers 1 through 5 on any prefix of a valid halting TM trace. -/
theorem eval_layers_1_to_5 {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    (hv : ValidTrace tm input output T) (hS : S ≤ (fullTrace tm input output T).length) :
    let X₀ : Fin S → Fin (simDim tm) → ℝ :=
      fun j ↦ simEmbed tm (traceTok tm input output T j.val)
    let X₅ := [tmLayer1 tm, tmLayer2 tm, tmLayer3 tm, tmLayer4 tm, tmLayer5 tm].foldl
      (fun X L ↦ L.apply X) X₀
    StateAfterL5 tm input output T X₅ := by
  classical
  intro X₀ X₅
  let X₁ := (tmLayer1 tm).apply X₀
  let X₂ := (tmLayer2 tm).apply X₁
  let X₃ := (tmLayer3 tm).apply X₂
  let X₄ := (tmLayer4 tm).apply X₃
  have hX₅_def : X₅ = (tmLayer5 tm).apply X₄ := rfl
  have hX₁ : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      X₁ i (simSlotFin tm s) =
        X₀ i (simSlotFin tm s) +
        (if s = .avgBOS then (if i.val = 0 then 0 else 1 / (i.val : ℝ))
         else if s = .avgIn then
           (if i.val = 0 then 0 else ((min (i.val - 1) input.length : ℕ) : ℝ) / (i.val : ℝ))
         else if s = .avgDelta then
           (if i.val = 0 then 0 else (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ))
         else if s = .phiSame 0 then
           (if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val) 0)
         else if s = .phiSame 1 then
           (if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val) 1)
         else 0) := by
    intro i s
    have hL1 : X₁ i = (X₀ i + (layer1Head tm).apply X₀ i) +
        (phiNormFF tm (slotInd .avgDelta) (slotInd .avgBOS) SimSlot.phiSame).apply
          (X₀ i + (layer1Head tm).apply X₀ i) := by
      simpa [X₁, tmLayer1] using singleHeadLayer_apply (layer1Head tm) _ X₀ i
    obtain ⟨hA0, hA1, hA2, hArest⟩ := layer1Head_apply_trace hv hS i
    have hZ_avg : X₀ i (simSlotFin tm .avgBOS) = 0 ∧ X₀ i (simSlotFin tm .avgIn) = 0 ∧
        X₀ i (simSlotFin tm .avgDelta) = 0 := by simp [X₀, simEmbed]
    set v₁ := X₀ i + (layer1Head tm).apply X₀ i
    have hv₁_delta : ∑ c, slotInd .avgDelta c * v₁ (simSlotFin tm c) =
        if i.val = 0 then 0 else (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ) := by
      rw [sum_slotInd]
      change X₀ i (simSlotFin tm .avgDelta) +
        (layer1Head tm).apply X₀ i (simSlotFin tm .avgDelta) = _
      rw [hZ_avg.2.2, zero_add, hA2]
    have hv₁_bos : ∑ c, slotInd .avgBOS c * v₁ (simSlotFin tm c) =
        if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      rw [sum_slotInd]
      change X₀ i (simSlotFin tm .avgBOS) + (layer1Head tm).apply X₀ i (simSlotFin tm .avgBOS) = _
      rw [hZ_avg.1, zero_add, hA0]
    have hhead_s : (layer1Head tm).apply X₀ i (simSlotFin tm s) =
        if s = .avgBOS then (if i.val = 0 then 0 else 1 / (i.val : ℝ))
        else if s = .avgIn then
          (if i.val = 0 then 0 else ((min (i.val - 1) input.length : ℕ) : ℝ) / (i.val : ℝ))
        else if s = .avgDelta then
          (if i.val = 0 then 0 else (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ))
        else 0 := by
      by_cases h1 : s = .avgBOS
      · subst h1; simpa using hA0
      · by_cases h2 : s = .avgIn
        · subst h2; simpa [h1] using hA1
        · by_cases h3 : s = .avgDelta
          · subst h3; simpa [h1, h2] using hA2
          · simpa [h1, h2, h3] using hArest s h1 h2 h3
    rw [hL1]
    change X₀ i (simSlotFin tm s) + (layer1Head tm).apply X₀ i (simSlotFin tm s) +
      (phiNormFF tm (slotInd .avgDelta) (slotInd .avgBOS) SimSlot.phiSame).apply v₁
        (simSlotFin tm s) = _
    rw [hhead_s]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hv₁_delta hv₁_bos ⊢
      rw [phiNormFF_apply_zero tm _ _ _ v₁ hv₁_delta hv₁_bos]
      split_ifs <;> simp
    · simp only [hi0, ↓reduceIte] at hv₁_delta hv₁_bos ⊢
      obtain ⟨hp0, hp1, hprest⟩ := phiNormFF_apply_scaled tm (slotInd .avgDelta) (slotInd .avgBOS)
        SimSlot.phiSame (by simp) v₁ (Nat.pos_of_ne_zero hi0) (traceHeadBefore tm input T i.val)
        hv₁_delta hv₁_bos
      by_cases hs0 : s = .phiSame 0
      · subst hs0; simp [hp0]
      · by_cases hs1 : s = .phiSame 1
        · subst hs1; simp [hp1]
        · rw [hprest s hs0 hs1]
          split_ifs <;> simp
  have hX₂ : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      X₂ i (simSlotFin tm s) = X₁ i (simSlotFin tm s) +
        (if s = .phiLeft 0 then
           (if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val - 1) 0)
         else if s = .phiLeft 1 then
           (if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val - 1) 1)
         else 0) := by
    intro i s
    have hL2 : X₂ i = X₁ i +
        (phiNormFF tm (fun c ↦ slotInd .avgDelta c - slotInd .avgBOS c)
          (slotInd .avgBOS) SimSlot.phiLeft).apply (X₁ i) := by
      simpa [X₂, tmLayer2] using mlpOnlyLayer_apply _ X₁ i
    rw [hL2]
    change X₁ i (simSlotFin tm s) + _ = _
    have havgB : X₁ i (simSlotFin tm .avgBOS) = if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      simp [hX₁, X₀, simEmbed]
    have havgD : X₁ i (simSlotFin tm .avgDelta) =
        if i.val = 0 then 0 else (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ) := by
      simp [hX₁, X₀, simEmbed]
    have hrow0 : ∑ c, (slotInd .avgDelta c - slotInd .avgBOS c) * X₁ i (simSlotFin tm c) =
        if i.val = 0 then 0
        else ((traceHeadBefore tm input T i.val - 1 : ℤ) : ℝ) / (i.val : ℝ) := by
      simp only [sub_mul, Finset.sum_sub_distrib, sum_slotInd, havgD, havgB]
      split_ifs <;> [ring; (push_cast; ring)]
    have hrow1 : ∑ c, slotInd .avgBOS c * X₁ i (simSlotFin tm c) =
        if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      rw [sum_slotInd, havgB]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hrow0 hrow1 ⊢
      rw [phiNormFF_apply_zero tm _ _ _ (X₁ i) hrow0 hrow1]
      split_ifs <;> simp
    · simp only [hi0, ↓reduceIte] at hrow0 hrow1 ⊢
      obtain ⟨hp0, hp1, hprest⟩ := phiNormFF_apply_scaled tm _ _ SimSlot.phiLeft (by simp) (X₁ i)
        (Nat.pos_of_ne_zero hi0) (traceHeadBefore tm input T i.val - 1) hrow0 hrow1
      by_cases hs0 : s = .phiLeft 0
      · subst hs0; simp [hp0]
      · by_cases hs1 : s = .phiLeft 1
        · subst hs1; simp [hp1]
        · rw [hprest s hs0 hs1]; simp [hs0, hs1]
  have hX₃ : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      X₃ i (simSlotFin tm s) = X₂ i (simSlotFin tm s) +
        (if s = .phiRight 0 then
           (if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val + 1) 0)
         else if s = .phiRight 1 then
           (if i.val = 0 then 0 else phiVec (traceHeadBefore tm input T i.val + 1) 1)
         else 0) := by
    intro i s
    have hL3 : X₃ i = X₂ i +
        (phiNormFF tm (fun c ↦ slotInd .avgDelta c + slotInd .avgBOS c)
          (slotInd .avgBOS) SimSlot.phiRight).apply (X₂ i) := by
      simpa [X₃, tmLayer3] using mlpOnlyLayer_apply _ X₂ i
    rw [hL3]
    change X₂ i (simSlotFin tm s) + _ = _
    have havgB : X₂ i (simSlotFin tm .avgBOS) = if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      simp [hX₂, hX₁, X₀, simEmbed]
    have havgD : X₂ i (simSlotFin tm .avgDelta) =
        if i.val = 0 then 0 else (traceHeadBefore tm input T i.val : ℝ) / (i.val : ℝ) := by
      simp [hX₂, hX₁, X₀, simEmbed]
    have hrow0 : ∑ c, (slotInd .avgDelta c + slotInd .avgBOS c) * X₂ i (simSlotFin tm c) =
        if i.val = 0 then 0
        else ((traceHeadBefore tm input T i.val + 1 : ℤ) : ℝ) / (i.val : ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib, sum_slotInd, havgD, havgB]
      split_ifs <;> [ring; (push_cast; ring)]
    have hrow1 : ∑ c, slotInd .avgBOS c * X₂ i (simSlotFin tm c) =
        if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      rw [sum_slotInd, havgB]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hrow0 hrow1 ⊢
      rw [phiNormFF_apply_zero tm _ _ _ (X₂ i) hrow0 hrow1]
      split_ifs <;> simp
    · simp only [hi0, ↓reduceIte] at hrow0 hrow1 ⊢
      obtain ⟨hp0, hp1, hprest⟩ := phiNormFF_apply_scaled tm _ _ SimSlot.phiRight (by simp) (X₂ i)
        (Nat.pos_of_ne_zero hi0) (traceHeadBefore tm input T i.val + 1) hrow0 hrow1
      by_cases hs0 : s = .phiRight 0
      · subst hs0; simp [hp0]
      · by_cases hs1 : s = .phiRight 1
        · subst hs1; simp [hp1]
        · rw [hprest s hs0 hs1]; simp [hs0, hs1]
  have hX₄ : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      X₄ i (simSlotFin tm s) = X₃ i (simSlotFin tm s) +
        (if s = .phiIn 0 then
           (if i.val = 0 then 0 else phiVec ((min (i.val - 1) input.length : ℕ) : ℤ) 0)
         else if s = .phiIn 1 then
           (if i.val = 0 then 0 else phiVec ((min (i.val - 1) input.length : ℕ) : ℤ) 1)
         else 0) := by
    intro i s
    have hL4 : X₄ i = X₃ i +
        (phiNormFF tm (slotInd .avgIn) (slotInd .avgBOS) SimSlot.phiIn).apply (X₃ i) := by
      simpa [X₄, tmLayer4] using mlpOnlyLayer_apply _ X₃ i
    rw [hL4]
    change X₃ i (simSlotFin tm s) + _ = _
    have havgB : X₃ i (simSlotFin tm .avgBOS) = if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      simp [hX₃, hX₂, hX₁, X₀, simEmbed]
    have havgI : X₃ i (simSlotFin tm .avgIn) =
        if i.val = 0 then 0 else ((min (i.val - 1) input.length : ℕ) : ℝ) / (i.val : ℝ) := by
      simp [hX₃, hX₂, hX₁, X₀, simEmbed]
    have hrow0 : ∑ c, slotInd .avgIn c * X₃ i (simSlotFin tm c) =
        if i.val = 0 then 0
        else (((min (i.val - 1) input.length : ℕ) : ℤ) : ℝ) / (i.val : ℝ) := by
      rw [sum_slotInd, havgI]; split_ifs <;> simp
    have hrow1 : ∑ c, slotInd .avgBOS c * X₃ i (simSlotFin tm c) =
        if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      rw [sum_slotInd, havgB]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hrow0 hrow1 ⊢
      rw [phiNormFF_apply_zero tm _ _ _ (X₃ i) hrow0 hrow1]
      split_ifs <;> simp
    · simp only [hi0, ↓reduceIte] at hrow0 hrow1 ⊢
      obtain ⟨hp0, hp1, hprest⟩ := phiNormFF_apply_scaled tm _ _ SimSlot.phiIn (by simp) (X₃ i)
        (Nat.pos_of_ne_zero hi0) ((min (i.val - 1) input.length : ℕ) : ℤ) hrow0 hrow1
      by_cases hs0 : s = .phiIn 0
      · subst hs0; simp [hp0]
      · by_cases hs1 : s = .phiIn 1
        · subst hs1; simp [hp1]
        · rw [hprest s hs0 hs1]; simp [hs0, hs1]
  have hX₅ : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      X₅ i (simSlotFin tm s) = X₄ i (simSlotFin tm s) +
        (if s = .isPosOne then (if i.val = 1 then 1 else 0) else 0) := by
    intro i s
    have hL5 : X₅ i = X₄ i +
        (signBitFF tm (fun c ↦ slotInd .avgBOS c - (3 / 4 : ℝ) * slotInd .constOne c)
          .isPosOne).apply (X₄ i) := by
      simpa [hX₅_def, tmLayer5] using mlpOnlyLayer_apply _ X₄ i
    rw [hL5]
    change X₄ i (simSlotFin tm s) + _ = _
    have havgB : X₄ i (simSlotFin tm .avgBOS) = if i.val = 0 then 0 else 1 / (i.val : ℝ) := by
      simp [hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
    have h1 : X₄ i (simSlotFin tm .constOne) = 1 := by
      simp [hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
    have hf : ∑ c, (slotInd .avgBOS c - (3 / 4 : ℝ) * slotInd .constOne c) *
        X₄ i (simSlotFin tm c) = (if i.val = 0 then 0 else 1 / (i.val : ℝ)) - 3 / 4 := by
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_slotInd,
        havgB, h1, mul_one]
    by_cases hi1 : i.val = 1
    · have ha : (0 : ℝ) < (if i.val = 0 then 0 else 1 / (i.val : ℝ)) - 3 / 4 := by
        simp [hi1]; norm_num
      obtain ⟨hpos, hrest⟩ := signBitFF_apply_pos tm _ .isPosOne (X₄ i) ha hf
      by_cases hs : s = .isPosOne
      · subst hs; simp [hpos, hi1]
      · rw [hrest s hs]; simp [hs]
    · have ha : (if i.val = 0 then 0 else 1 / (i.val : ℝ)) - 3 / 4 < 0 := by
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]; norm_num
        · have hge2 : (2 : ℝ) ≤ (i.val : ℝ) := by
            have : 2 ≤ i.val := by omega
            exact_mod_cast this
          have hle : 1 / (i.val : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hge2
          simp only [hi0, ↓reduceIte]
          linarith
      rw [signBitFF_apply_neg tm _ .isPosOne (X₄ i) ha hf s]
      simp [hi1]
  refine
    { constOne := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isBOS := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isInSym := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isStepTok := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isOutSym := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isEOS := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isWrite := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isMoveLeft := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isMoveStay := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isMoveRight := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      curState := fun i q ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      oldSym := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      newSym := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      phiSame := fun i c ↦ by fin_cases c <;> simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      phiLeft := fun i c ↦ by fin_cases c <;> simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      phiRight := fun i c ↦ by fin_cases c <;> simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      phiIn := fun i c ↦ by fin_cases c <;> simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      isPosOne := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      keyPhi_zero := fun i c ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      queryPhi_zero := fun i c ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      attPhi_zero := fun i c ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      attDelta_zero := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      mismatchNorm_zero := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      matchBit_zero := fun i ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      rawSym_zero := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      scaledSym_zero := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      attSym_zero := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      trueSym_zero := fun i a ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed]
      outLogit_zero := fun i v ↦ by simp [hX₅, hX₄, hX₃, hX₂, hX₁, X₀, simEmbed] }

end SimulatorConstruction

end Papers.arxiv_2605_20531
