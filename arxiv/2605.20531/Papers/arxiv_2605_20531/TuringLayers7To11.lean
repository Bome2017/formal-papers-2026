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

public import Papers.arxiv_2605_20531.TuringLayer6

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layers 7–11 of the TM Simulator: Saturated Tape Lookup and Symbol Decoding

This module constructs Layers 7 through 11 of the fixed-size decoder-only projected pre-norm
Transformer simulating a deterministic single-tape Turing machine:

- **Layer 7** (`layer7Head`, `tmLayer7`): strict causal saturated attention querying `queryPhi`
  against prior write keys `keyPhi` and averaging the telescoping symbol-delta vectors
  `newSym - oldSym`, followed by a projected pre-norm MLP computing the `L¹` mismatch norm
  `mismatchNorm` between `attPhi` and `queryPhi`.
- **Layer 8** (`tmLayer8`): threshold sign MLP producing `matchBit ∈ {0, 1}` (`1` iff some prior
  write targeted `queryCell`).
- **Layer 9** (`tmLayer9`): layer-normalized decoding of `attDelta` into `rawSym : Symbol → ℝ`
  (exact one-hot on match, bounded in `[0, √2]` on mismatch).
- **Layer 10** (`tmLayer10`): homogeneous zero-bias ReLU gating combining `rawSym` and `matchBit`
  into a positively scaled one-hot vector `scaledSym : Option Symbol → ℝ`.
- **Layer 11** (`tmLayer11`): balanced layer normalization cancelling the positive scale factor
  to recover exact one-hot `attSym a = optSymOneHot (traceTapeBefore ... (traceQueryCell ...)) a`.

## Main definitions

- `layer7Head`, `tmLayer7`, `tmLayer8`, `tmLayer9`, `tmLayer10`, `tmLayer11`: Layers 7–11.
- `StateAfterL11`: exact residual-stream invariant after Layers 1–11.

## Main results

- `eval_layers_7_to_11`: exact evaluation of Layers 7–11 from `StateAfterL6` to `StateAfterL11`.
-/

public section

namespace Papers.arxiv_2605_20531

open scoped BigOperators
open Cslib.Turing

/-- Pre-norm index type for Layer 7's saturated tape-lookup attention head (squared norm `6`). -/
abbrev L7NormIdx (Symbol : Type) :=
  Fin 2 ⊕ Fin 2 ⊕ Fin 3 ⊕ Option Symbol ⊕ Option Symbol

/-- Head dimension index type for Layer 7 (`2` key/query coords + `1` write flag + `Option Symbol`
telescoping deltas). -/
abbrev L7HeadIdx (Symbol : Type) := Fin 2 ⊕ Unit ⊕ Option Symbol

/-- Pre-norm index type for Layer 10 (`rawSym` + `matchBit` + `constOne`). -/
abbrev L10NormIdx (Symbol : Type) := Symbol ⊕ Bool

/-- Hidden unit index type for Layer 10 (`Symbol` gated branches + `1` blank fallback branch). -/
abbrev L10FFIdx (Symbol : Type) := Symbol ⊕ Unit

section Layers7To11

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Readout functional table for Layer 7's balanced pre-norm projection. -/
def l7Readout {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (r : L7NormIdx Symbol) : SimSlot Symbol State → ℝ :=
  match r with
  | .inl c => slotInd (.queryPhi c)
  | .inr (.inl c) => slotInd (.keyPhi c)
  | .inr (.inr (.inl k)) =>
      if k = 0 then fun slot ↦ slotInd .constOne slot - slotInd .isWrite slot
      else if k = 1 then signedBitFunctional .isWrite
      else slotInd .constOne
  | .inr (.inr (.inr (.inl a))) => slotInd (.oldSym a)
  | .inr (.inr (.inr (.inr a))) => slotInd (.newSym a)

private noncomputable def l7WQEntry (scale : ℝ)
    (h : L7HeadIdx Symbol) (p : L7NormIdx Symbol ⊕ L7NormIdx Symbol) : ℝ :=
  match h, p with
  | .inl c, .inl (.inl c') => if c' = c then scale else 0
  | .inr (.inl ()), .inl (.inr (.inr (.inl k))) => if k = 2 then 2 * scale else 0
  | _, _ => 0

private noncomputable def l7WKEntry (scale : ℝ)
    (h : L7HeadIdx Symbol) (p : L7NormIdx Symbol ⊕ L7NormIdx Symbol) : ℝ :=
  match h, p with
  | .inl c, .inl (.inr (.inl c')) => if c' = c then scale else 0
  | .inr (.inl ()), .inl (.inr (.inr (.inl k))) =>
      if k = 1 ∨ k = 2 then (1 / 2 : ℝ) * scale else 0
  | _, _ => 0

private noncomputable def l7WVEntry [DecidableEq Symbol] (scale : ℝ)
    (h : L7HeadIdx Symbol) (p : L7NormIdx Symbol ⊕ L7NormIdx Symbol) : ℝ :=
  match h, p with
  | .inl c, .inl (.inr (.inl c')) => if c' = c then scale else 0
  | .inr (.inr a), .inl (.inr (.inr (.inr (.inl a')))) => if a' = a then -scale else 0
  | .inr (.inr a), .inl (.inr (.inr (.inr (.inr a')))) => if a' = a then scale else 0
  | _, _ => 0

private def l7WOEntry {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (slot : SimSlot Symbol State) (h : L7HeadIdx Symbol) : ℝ :=
  match h with
  | .inl c => if slot = .attPhi c then 1 else 0
  | .inr (.inl ()) => 0
  | .inr (.inr a) => if slot = .attDelta a then 1 else 0

/-- Layer 7 strict causal saturated attention head performing exact tape-cell lookup via
telescoping symbol differences. -/
noncomputable def layer7Head (tm : SingleTapeTM Symbol) :
    AttentionHead (simDim tm)
      (2 * Fintype.card (L7NormIdx Symbol)) (Fintype.card (L7HeadIdx Symbol)) := by
  classical
  let eSlot := simSlotFin tm
  let eN := doubleEquiv (L7NormIdx Symbol)
  let eH := Fintype.equivFin (L7HeadIdx Symbol)
  let scale : ℝ := Real.sqrt ((6 : ℝ) / (Fintype.card (L7NormIdx Symbol) : ℝ))
  refine
    { proj := balancedProj eN eSlot l7Readout
      wQ := matOf eH eN (l7WQEntry scale)
      wK := matOf eH eN (l7WKEntry scale)
      wV := matOf eH eN (l7WVEntry scale)
      wO := matOf eSlot eH l7WOEntry }

/-- Layer 7 MLP: computes the `L¹` norm of `layerNorm (attPhi - queryPhi, -(attPhi - queryPhi))`
into `.mismatchNorm` (`0` on exact match, `≥ 2` on any mismatch). -/
noncomputable def l7FF (tm : SingleTapeTM Symbol) :
    FeedForwardBlock (simDim tm)
      (2 * Fintype.card (Fin 2)) (Fintype.card (Fin (2 * Fintype.card (Fin 2)) × Bool)) := by
  classical
  let eSlot := simSlotFin tm
  let e4 := doubleEquiv (Fin 2)
  let eFF := Fintype.equivFin (Fin (2 * Fintype.card (Fin 2)) × Bool)
  refine
    { proj := balancedProj e4 eSlot fun c slot ↦
        slotInd (.attPhi c) slot - slotInd (.queryPhi c) slot
      w1 := matOf eFF (Equiv.refl _) fun p r ↦
        if r = p.1 then (if p.2 then 1 else -1) else 0
      b1 := 0
      w2 := matOf eSlot eFF fun slot _ ↦ if slot = .mismatchNorm then 1 else 0
      b2 := 0 }

/-- Layer 7: saturated tape lookup head + mismatch-norm MLP. -/
noncomputable def tmLayer7 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) :=
  singleHeadLayer (layer7Head tm) (l7FF tm)

/-- Layer 8: threshold MLP writing `matchBit = 1` iff `mismatchNorm < 1`. -/
noncomputable def tmLayer8 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  exact mlpOnlyLayer
    (signBitFF tm (fun c ↦ slotInd .constOne c - slotInd .mismatchNorm c) .matchBit)

/-- Layer 9: layer-normalized decoding of `attDelta` into `rawSym : Symbol → ℝ`. -/
noncomputable def tmLayer9 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  let eSlot := simSlotFin tm
  let eOpt := Fintype.equivFin (Option Symbol)
  let eSym := Fintype.equivFin Symbol
  let scale : ℝ := Real.sqrt ((2 : ℝ) / (Fintype.card (Option Symbol) : ℝ))
  let ff : FeedForwardBlock (simDim tm)
      (Fintype.card (Option Symbol)) (Fintype.card Symbol) :=
    { proj := matOf eOpt eSlot fun a slot ↦ slotInd (.attDelta a) slot
      w1 := matOf eSym eOpt fun s a ↦ if a = some s then scale else 0
      b1 := 0
      w2 := matOf eSlot eSym fun slot s ↦ if slot = .rawSym s then 1 else 0
      b2 := 0 }
  exact mlpOnlyLayer ff

/-- Readout functional table for Layer 10's balanced projection `(rawSym, matchBit, constOne)`. -/
def l10Readout {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (r : L10NormIdx Symbol) : SimSlot Symbol State → ℝ :=
  match r with
  | .inl s => slotInd (.rawSym s)
  | .inr false => slotInd .matchBit
  | .inr true => slotInd .constOne

private noncomputable def l10W1Entry [DecidableEq Symbol]
    (h : L10FFIdx Symbol) (p : L10NormIdx Symbol ⊕ L10NormIdx Symbol) : ℝ :=
  match h, p with
  | .inl s, .inl (.inl s') => if s' = s then 1 else 0
  | .inl _, .inl (.inr false) => 2
  | .inl _, .inl (.inr true) => -(5 / 2 : ℝ)
  | .inr (), .inl (.inr true) => (1 / 2 : ℝ)
  | _, _ => 0

private def l10W2Entry {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (slot : SimSlot Symbol State) (h : L10FFIdx Symbol) : ℝ :=
  match h with
  | .inl s =>
      if slot = .scaledSym (some s) then 1
      else if slot = .scaledSym none then -1
      else 0
  | .inr () => if slot = .scaledSym none then 1 else 0

/-- Layer 10: zero-bias homogeneous ReLU gating of `(rawSym, matchBit)` into a positively scaled
one-hot vector `scaledSym : Option Symbol → ℝ`. -/
noncomputable def tmLayer10 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  let eSlot := simSlotFin tm
  let eN := doubleEquiv (L10NormIdx Symbol)
  let eFF := Fintype.equivFin (L10FFIdx Symbol)
  let ff : FeedForwardBlock (simDim tm)
      (2 * Fintype.card (L10NormIdx Symbol)) (Fintype.card (L10FFIdx Symbol)) :=
    { proj := balancedProj eN eSlot l10Readout
      w1 := matOf eFF eN l10W1Entry
      b1 := 0
      w2 := matOf eSlot eFF l10W2Entry
      b2 := 0 }
  exact mlpOnlyLayer ff

/-- Layer 11: balanced layer normalization cancelling the positive scale of `scaledSym` to
recover exact one-hot `attSym : Option Symbol → ℝ`. -/
noncomputable def tmLayer11 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  let eSlot := simSlotFin tm
  let eN := doubleEquiv (Option Symbol)
  let eFF := Fintype.equivFin (Option Symbol)
  let invSqrtK : ℝ := 1 / Real.sqrt (Fintype.card (Option Symbol) : ℝ)
  let ff : FeedForwardBlock (simDim tm)
      (2 * Fintype.card (Option Symbol)) (Fintype.card (Option Symbol)) :=
    { proj := balancedProj eN eSlot fun a slot ↦ slotInd (.scaledSym a) slot
      w1 := matOf eFF eN fun a p ↦
        match p with
        | .inl a' => if a' = a then invSqrtK else 0
        | .inr _ => 0
      b1 := 0
      w2 := matOf eSlot eFF fun slot a ↦ if slot = .attSym a then 1 else 0
      b2 := 0 }
  exact mlpOnlyLayer ff

/-- Residual stream invariant after Layers 1 through 11 at every non-EOS trace position. -/
structure StateAfterL11 (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ)
    {S : ℕ} (X : Fin S → Fin (simDim tm) → ℝ) : Prop where
  constOne (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .constOne) = 1
  isBOS (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .isBOS) = if tokIsBos (traceTok tm input output T i.val) then 1 else 0
  isInSym (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .isInSym) = if tokIsInSym (traceTok tm input output T i.val) then 1 else 0
  isStepTok (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .isStepTok) =
      if tokIsStepTok (traceTok tm input output T i.val) then 1 else 0
  isEOS (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .isEOS) = if tokIsEos (traceTok tm input output T i.val) then 1 else 0
  isMoveStay (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .isMoveStay) =
      if tokIsStepTok (traceTok tm input output T i.val) &&
          decide (tokDelta tm (traceTok tm input output T i.val) = 0) then 1 else 0
  curState (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false)
      (q : Option tm.State) :
    X i (simSlotFin tm (.curState q)) =
      by classical exact if tokNextState tm (traceTok tm input output T i.val) = q then 1 else 0
  newSym (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false)
      (a : Option Symbol) :
    X i (simSlotFin tm (.newSym a)) =
      optSymOneHot (tokNewSym tm (traceTok tm input output T i.val)) a
  isPosOne (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    X i (simSlotFin tm .isPosOne) = if i.val = 1 then 1 else 0
  attSym (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false)
      (a : Option Symbol) :
    X i (simSlotFin tm (.attSym a)) =
      optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a
  trueSym_zero (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false)
      (a : Option Symbol) : X i (simSlotFin tm (.trueSym a)) = 0
  outLogit_zero (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false)
      (v : SimVocab Symbol tm.State) : X i (simSlotFin tm (.outLogit v)) = 0

omit [Inhabited Symbol] [Fintype Symbol] in
private lemma optSymOneHot_eq_ite [DecidableEq Symbol] (b a : Option Symbol) :
    optSymOneHot b a = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h; simp [optSymOneHot_self]
  · simp [optSymOneHot_of_ne h, h]

private lemma relu_le_of_le {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ b) : relu x ≤ b := by
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h]; exact hx
  · rw [relu_of_nonpos h]; exact hb

private lemma attentionHead_apply_eq_wO_mulVec {d dNorm dHead S : ℕ}
    (h : AttentionHead d dNorm dHead) (X : Fin S → Fin d → ℝ) {i : Fin S} (hi : 0 < i.val) :
    let maxS := (strictPast i).sup' (strictPast_nonempty hi) (h.score X i)
    let A := (strictPast i).filter fun j ↦ h.score X i j = maxS
    h.apply X i = h.wO.mulVec fun r ↦
      (∑ j ∈ A, h.wV.mulVec (h.normed X j) r) / (A.card : ℝ) := by
  obtain ⟨j0, hj0, hjm⟩ := Finset.exists_mem_eq_sup' (strictPast_nonempty hi) (h.score X i)
  exact h.apply_of_maxScore X hi
    (fun j hj ↦ Finset.le_sup' (h.score X i) hj) ⟨j0, hj0, hjm.symm⟩

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < (3 / 2 : ℝ) := by
  have h : Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rwa [Real.sqrt_sq (by norm_num)] at h

/-- Helper: exact evaluation of `layer7Head` on `StateAfterL6`. -/
private lemma eval_layer7Head {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    (hv : ValidTrace tm input output T) (hS : S ≤ (fullTrace tm input output T).length)
    {X₆ : Fin S → Fin (simDim tm) → ℝ} (h6 : StateAfterL6 tm input output T X₆) (i : Fin S)
    (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    let pw := priorWrites tm input output T i.val (traceQueryCell tm input T i.val)
    let out := (layer7Head tm).apply X₆ i
    (∀ s : SimSlot Symbol tm.State,
      (∀ c : Fin 2, s ≠ .attPhi c) → (∀ a : Option Symbol, s ≠ .attDelta a) →
        out (simSlotFin tm s) = 0) ∧
    (pw.Nonempty →
      (∀ c : Fin 2,
        out (simSlotFin tm (.attPhi c)) = phiVec (traceQueryCell tm input T i.val) c) ∧
      (∀ a : Option Symbol,
        out (simSlotFin tm (.attDelta a)) =
          (optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a -
            optSymOneHot none a) / (pw.card : ℝ))) ∧
    (pw = ∅ →
      ∃ c : Fin 2,
        out (simSlotFin tm (.attPhi c)) ≠ phiVec (traceQueryCell tm input T i.val) c) := by
  classical
  intro pw out
  set eN := doubleEquiv (L7NormIdx Symbol)
  set eH := Fintype.equivFin (L7HeadIdx Symbol)
  set scale : ℝ := Real.sqrt ((6 : ℝ) / (Fintype.card (L7NormIdx Symbol) : ℝ))
  let u : Fin S → L7NormIdx Symbol → ℝ :=
    fun j r ↦ ∑ c, l7Readout r c * X₆ j (simSlotFin tm c)
  have hu : ∀ (j : Fin S) (r : L7NormIdx Symbol),
      u j r =
        match r with
        | .inl c => X₆ j (simSlotFin tm (.queryPhi c))
        | .inr (.inl c) => X₆ j (simSlotFin tm (.keyPhi c))
        | .inr (.inr (.inl k)) =>
            if k = 0 then 1 - X₆ j (simSlotFin tm .isWrite)
            else if k = 1 then 2 * X₆ j (simSlotFin tm .isWrite) - 1
            else 1
        | .inr (.inr (.inr (.inl a))) => X₆ j (simSlotFin tm (.oldSym a))
        | .inr (.inr (.inr (.inr a))) => X₆ j (simSlotFin tm (.newSym a)) := by
    intro j r
    rcases r with c | c | k | a | a
    · simp [u, l7Readout, sum_slotInd]
    · simp [u, l7Readout, sum_slotInd]
    · fin_cases k
      · simp [u, l7Readout, sub_mul, Finset.sum_sub_distrib, sum_slotInd, h6.constOne j]
      · simp [u, l7Readout, sum_signedBitFunctional, h6.constOne j]
      · simp [u, l7Readout, sum_slotInd, h6.constOne j]
    · simp [u, l7Readout, sum_slotInd]
    · simp [u, l7Readout, sum_slotInd]
  have hsq6 : ∀ j : Fin S, ∑ r : L7NormIdx Symbol, (u j r) ^ 2 = 6 := by
    intro j
    simp only [Fintype.sum_sum_type, hu]
    have hq : ∑ c : Fin 2, (X₆ j (simSlotFin tm (.queryPhi c))) ^ 2 = 1 := by
      rw [Fin.sum_univ_two, h6.queryPhi j 0, h6.queryPhi j 1]
      split_ifs <;> exact phiVec_sq_sum _
    have hk : (∑ c : Fin 2, (X₆ j (simSlotFin tm (.keyPhi c))) ^ 2) +
        (1 - X₆ j (simSlotFin tm .isWrite)) ^ 2 = 1 := by
      rw [Fin.sum_univ_two, h6.keyPhi j 0, h6.keyPhi j 1, h6.isWrite j]
      split_ifs
      · simpa using phiVec_sq_sum (traceWriteCell tm input T j.val)
      · norm_num
    have hw : (2 * X₆ j (simSlotFin tm .isWrite) - 1) ^ 2 = 1 := by
      rw [h6.isWrite j]; split_ifs <;> norm_num
    have hold : ∑ a : Option Symbol, (X₆ j (simSlotFin tm (.oldSym a))) ^ 2 = 1 := by
      simp_rw [h6.oldSym j]; exact sum_optSymOneHot_sq _
    have hnew : ∑ a : Option Symbol, (X₆ j (simSlotFin tm (.newSym a))) ^ 2 = 1 := by
      simp_rw [h6.newSym j]; exact sum_optSymOneHot_sq _
    have h3 : ∑ k : Fin 3,
        (if k = 0 then 1 - X₆ j (simSlotFin tm .isWrite)
         else if k = 1 then 2 * X₆ j (simSlotFin tm .isWrite) - 1 else 1) ^ 2 =
        (1 - X₆ j (simSlotFin tm .isWrite)) ^ 2 + 2 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_pow, hw]
      ring
    rw [hq, h3, hold, hnew]
    linarith
  have hnorm : ∀ (j : Fin S) (r : L7NormIdx Symbol),
      scale * (layer7Head tm).normed X₆ j (eN (.inl r)) = u j r := by
    intro j r
    rw [AttentionHead.normed_eq]
    have hproj : (layer7Head tm).proj.mulVec (X₆ j) = balancedOfEquiv eN (u j) := by
      simpa [layer7Head, eN, u] using balancedProj_mulVec eN (simSlotFin tm) l7Readout (X₆ j)
    rw [hproj]
    simpa [scale] using scale_mul_layerNorm_balanced eN (S := 6) (by norm_num) (hsq6 j) r
  have hwQ_eq : (layer7Head tm).wQ = matOf eH eN (l7WQEntry scale) := rfl
  have hwK_eq : (layer7Head tm).wK = matOf eH eN (l7WKEntry scale) := rfl
  have hwV_eq : (layer7Head tm).wV = matOf eH eN (l7WVEntry scale) := rfl
  have hwO_eq : (layer7Head tm).wO = matOf (simSlotFin tm) eH l7WOEntry := rfl
  have hQ_eval : ∀ (j : Fin S) (h : L7HeadIdx Symbol),
      (layer7Head tm).wQ.mulVec ((layer7Head tm).normed X₆ j) (eH h) =
        match h with
        | .inl c => X₆ j (simSlotFin tm (.queryPhi c))
        | .inr (.inl ()) => 2
        | .inr (.inr _) => 0 := by
    intro j h
    rw [hwQ_eq, matOf_mulVec, Fintype.sum_sum_type]
    rcases h with c | ⟨⟩ | a
    · simp only [l7WQEntry, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type]
      simp [ite_mul, Finset.sum_ite_eq', hnorm, hu]
    · simp only [l7WQEntry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fintype.sum_sum_type]
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, mul_assoc, hnorm, hu]
      ring
    · simp [l7WQEntry]
  have hK_eval : ∀ (j : Fin S) (h : L7HeadIdx Symbol),
      (layer7Head tm).wK.mulVec ((layer7Head tm).normed X₆ j) (eH h) =
        match h with
        | .inl c => X₆ j (simSlotFin tm (.keyPhi c))
        | .inr (.inl ()) => X₆ j (simSlotFin tm .isWrite)
        | .inr (.inr _) => 0 := by
    intro j h
    rw [hwK_eq, matOf_mulVec, Fintype.sum_sum_type]
    rcases h with c | ⟨⟩ | a
    · simp only [l7WKEntry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fintype.sum_sum_type]
      simp [ite_mul, Finset.sum_ite_eq', hnorm, hu]
    · simp only [l7WKEntry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fintype.sum_sum_type]
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, zero_mul,
        zero_add, mul_assoc, hnorm, hu]
      ring
    · simp [l7WKEntry]
  have hV_eval : ∀ (j : Fin S) (h : L7HeadIdx Symbol),
      (layer7Head tm).wV.mulVec ((layer7Head tm).normed X₆ j) (eH h) =
        match h with
        | .inl c => X₆ j (simSlotFin tm (.keyPhi c))
        | .inr (.inl ()) => 0
        | .inr (.inr a) => X₆ j (simSlotFin tm (.newSym a)) - X₆ j (simSlotFin tm (.oldSym a)) := by
    intro j h
    rw [hwV_eq, matOf_mulVec, Fintype.sum_sum_type]
    rcases h with c | ⟨⟩ | a
    · simp only [l7WVEntry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fintype.sum_sum_type]
      simp [ite_mul, Finset.sum_ite_eq', hnorm, hu]
    · simp [l7WVEntry]
    · simp only [l7WVEntry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fintype.sum_sum_type]
      simp only [ite_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hnorm, hu]
      ring
  have hscore : ∀ j : Fin S,
      (layer7Head tm).score X₆ i j =
        X₆ i (simSlotFin tm (.queryPhi 0)) * X₆ j (simSlotFin tm (.keyPhi 0)) +
        X₆ i (simSlotFin tm (.queryPhi 1)) * X₆ j (simSlotFin tm (.keyPhi 1)) +
        2 * X₆ j (simSlotFin tm .isWrite) := by
    intro j
    rw [AttentionHead.score_eq, ← Equiv.sum_comp eH]
    simp only [hQ_eval, hK_eval, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fintype.sum_unique (ι := Unit), mul_zero, Finset.sum_const_zero, add_zero]
  have hqi : ∀ c : Fin 2,
      X₆ i (simSlotFin tm (.queryPhi c)) = phiVec (traceQueryCell tm input T i.val) c := by
    intro c
    rw [h6.queryPhi i c, hnotEos]
    simp
  have hscore_le : ∀ j : Fin S, (layer7Head tm).score X₆ i j ≤ 3 := by
    intro j
    rw [hscore j, hqi 0, hqi 1, h6.keyPhi j 0, h6.keyPhi j 1, h6.isWrite j]
    split_ifs
    · linarith [phiVec_dot_le_one (traceQueryCell tm input T i.val)
        (traceWriteCell tm input T j.val)]
    · norm_num
  have hscore_eq3 : ∀ j : Fin S,
      (layer7Head tm).score X₆ i j = 3 ↔
        tokIsWrite (traceTok tm input output T j.val) = true ∧
        traceWriteCell tm input T j.val = traceQueryCell tm input T i.val := by
    intro j
    rw [hscore j, hqi 0, hqi 1, h6.keyPhi j 0, h6.keyPhi j 1, h6.isWrite j]
    constructor
    · intro h3
      by_cases hw : tokIsWrite (traceTok tm input output T j.val) = true
      · refine ⟨hw, ?_⟩
        simp only [hw, ↓reduceIte] at h3
        by_contra hne
        have hlt := phiVec_dot_lt_one_of_ne (Ne.symm hne)
        linarith
      · simp only [hw] at h3
        norm_num at h3
    · rintro ⟨hw, hcell⟩
      simp only [hw, hcell, ↓reduceIte]
      linarith [phiVec_dot_self (traceQueryCell tm input T i.val)]
  have hout_other : ∀ (s : SimSlot Symbol tm.State),
      (∀ c : Fin 2, s ≠ .attPhi c) → (∀ a : Option Symbol, s ≠ .attDelta a) →
        out (simSlotFin tm s) = 0 := by
    intro s h1 h2
    by_cases hi : 0 < i.val
    · rw [show out = (layer7Head tm).apply X₆ i from rfl,
        attentionHead_apply_eq_wO_mulVec (layer7Head tm) X₆ hi, hwO_eq, matOf_mulVec]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rcases h with c | ⟨⟩ | a
      · simp [l7WOEntry, h1 c]
      · simp [l7WOEntry]
      · simp [l7WOEntry, h2 a]
    · have hi0 : i.val = 0 := by omega
      simp [out, (layer7Head tm).apply_zero X₆ hi0]
  have hout_from_avg : ∀ (avg : Fin (Fintype.card (L7HeadIdx Symbol)) → ℝ),
      (∀ c : Fin 2, (layer7Head tm).wO.mulVec avg (simSlotFin tm (.attPhi c)) = avg (eH (.inl c))) ∧
      (∀ a : Option Symbol,
        (layer7Head tm).wO.mulVec avg (simSlotFin tm (.attDelta a)) =
          avg (eH (.inr (.inr a)))) := by
    intro avg
    constructor
    · intro c
      rw [hwO_eq, matOf_mulVec, Fintype.sum_sum_type]
      simp [l7WOEntry]
    · intro a
      rw [hwO_eq, matOf_mulVec, Fintype.sum_sum_type]
      simp only [l7WOEntry, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add]
      have hne : ∀ c : Fin 2, (SimSlot.attDelta a : SimSlot Symbol tm.State) ≠ .attPhi c := by
        intro c; simp
      simp [hne]
  refine ⟨hout_other, ?_, ?_⟩
  · intro hne
    obtain ⟨k0, hk0⟩ := hne
    have hk0_mem := (mem_priorWrites tm input output T i.val k0 _).mp hk0
    have hi_pos : 0 < i.val := Nat.lt_of_le_of_lt (Nat.zero_le k0) hk0_mem.1
    let j0 : Fin S := ⟨k0, Nat.lt_trans hk0_mem.1 i.isLt⟩
    have hj0_past : j0 ∈ strictPast i := mem_strictPast.mpr hk0_mem.1
    have hj0_score : (layer7Head tm).score X₆ i j0 = 3 :=
      (hscore_eq3 j0).mpr ⟨hk0_mem.2.1, hk0_mem.2.2⟩
    have happ := (layer7Head tm).apply_of_maxScore X₆ hi_pos (M := 3)
      (fun j _ ↦ hscore_le j) ⟨j0, hj0_past, hj0_score⟩
    set A := (strictPast i).filter fun j ↦ (layer7Head tm).score X₆ i j = 3
    have hbij : A.card = pw.card ∧
        ∀ f : ℕ → ℝ, ∑ j ∈ A, f j.val = ∑ k ∈ pw, f k := by
      have hmem : ∀ j : Fin S, j ∈ A ↔ j.val ∈ pw := by
        intro j
        simp only [A, Finset.mem_filter, mem_strictPast, hscore_eq3, pw, mem_priorWrites]
      constructor
      · refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj; exact (hmem j).mp hj
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          have hklt : k < i.val := ((mem_priorWrites tm input output T i.val k _).mp hk).1
          exact ⟨⟨k, Nat.lt_trans hklt i.isLt⟩, (hmem _).mpr hk, rfl⟩
      · intro f
        refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact (hmem j).mp hj
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          have hklt : k < i.val := ((mem_priorWrites tm input output T i.val k _).mp hk).1
          exact ⟨⟨k, Nat.lt_trans hklt i.isLt⟩, (hmem _).mpr hk, rfl⟩
        · intro _ _; rfl
    have hpw_pos : (0 : ℝ) < (pw.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k0, hk0⟩)
    constructor
    · intro c
      rw [show out = (layer7Head tm).apply X₆ i from rfl, happ, (hout_from_avg _).1 c]
      have hsum : ∑ j ∈ A, (layer7Head tm).wV.mulVec ((layer7Head tm).normed X₆ j) (eH (.inl c)) =
          (pw.card : ℝ) * phiVec (traceQueryCell tm input T i.val) c := by
        calc
          ∑ j ∈ A, (layer7Head tm).wV.mulVec ((layer7Head tm).normed X₆ j) (eH (.inl c))
              = ∑ j ∈ A, phiVec (traceQueryCell tm input T i.val) c := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rw [hV_eval j (.inl c)]
                  dsimp only
                  rw [h6.keyPhi j c]
                  have hj3 : (layer7Head tm).score X₆ i j = 3 := (Finset.mem_filter.mp hj).2
                  obtain ⟨hw, hcell⟩ := (hscore_eq3 j).mp hj3
                  simp [hw, hcell]
          _ = (A.card : ℝ) * phiVec (traceQueryCell tm input T i.val) c := by
                simp
          _ = (pw.card : ℝ) * phiVec (traceQueryCell tm input T i.val) c := by
                rw [hbij.1]
      rw [hsum, hbij.1, mul_div_cancel_left₀ _ (ne_of_gt hpw_pos)]
    · intro a
      rw [show out = (layer7Head tm).apply X₆ i from rfl, happ, (hout_from_avg _).2 a, hbij.1]
      have hilt : i.val < (fullTrace tm input output T).length := Nat.lt_of_lt_of_le i.isLt hS
      have htel := (hv.telescoping_tape_sum hilt (traceQueryCell tm input T i.val)).2 a
      have hsum : ∑ j ∈ A,
          (layer7Head tm).wV.mulVec ((layer7Head tm).normed X₆ j) (eH (.inr (.inr a))) =
          optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a -
            optSymOneHot none a := by
        calc
          ∑ j ∈ A, (layer7Head tm).wV.mulVec ((layer7Head tm).normed X₆ j) (eH (.inr (.inr a)))
              = ∑ j ∈ A, tokDeltaVec tm (traceTok tm input output T j.val) a := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [hV_eval j (.inr (.inr a))]
                  dsimp only
                  rw [h6.newSym j a, h6.oldSym j a, tokDeltaVec_eq]
          _ = ∑ k ∈ pw, tokDeltaVec tm (traceTok tm input output T k) a :=
                hbij.2 (fun k ↦ tokDeltaVec tm (traceTok tm input output T k) a)
          _ = optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a -
                optSymOneHot none a := htel
      rw [hsum]
  · intro hemp
    by_contra hall
    push Not at hall
    by_cases hi0 : i.val = 0
    · have h0 : out (simSlotFin tm (.attPhi 0)) = 0 ∧ out (simSlotFin tm (.attPhi 1)) = 0 := by
        simp [out, (layer7Head tm).apply_zero X₆ hi0]
      have hsq := phiVec_sq_sum (traceQueryCell tm input T i.val)
      rw [← hall 0, ← hall 1, h0.1, h0.2] at hsq
      norm_num at hsq
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      set maxS := (strictPast i).sup' (strictPast_nonempty hi_pos) ((layer7Head tm).score X₆ i)
      set A := (strictPast i).filter fun j ↦ (layer7Head tm).score X₆ i j = maxS
      have hA_ne : A.Nonempty := by
        obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' (strictPast_nonempty hi_pos)
          ((layer7Head tm).score X₆ i)
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
      have hdot_lt : ∀ j ∈ A,
          phiVec (traceQueryCell tm input T i.val) 0 * X₆ j (simSlotFin tm (.keyPhi 0)) +
          phiVec (traceQueryCell tm input T i.val) 1 * X₆ j (simSlotFin tm (.keyPhi 1)) < 1 := by
        intro j hj
        have hjpast : j.val < i.val := mem_strictPast.mp (Finset.mem_filter.mp hj).1
        rw [h6.keyPhi j 0, h6.keyPhi j 1]
        by_cases hw : tokIsWrite (traceTok tm input output T j.val) = true
        · simp only [hw, ↓reduceIte]
          have hne_cell : traceQueryCell tm input T i.val ≠ traceWriteCell tm input T j.val := by
            intro heq
            have hmem : j.val ∈ pw :=
              (mem_priorWrites tm input output T i.val j.val _).mpr ⟨hjpast, hw, heq.symm⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty _ hmem
          exact phiVec_dot_lt_one_of_ne hne_cell
        · simp [hw]
      have hsum_lt :
          ∑ j ∈ A,
            (phiVec (traceQueryCell tm input T i.val) 0 * X₆ j (simSlotFin tm (.keyPhi 0)) +
             phiVec (traceQueryCell tm input T i.val) 1 * X₆ j (simSlotFin tm (.keyPhi 1))) <
          ∑ _j ∈ A, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hA_ne hdot_lt
      have hout_c : ∀ c : Fin 2,
          out (simSlotFin tm (.attPhi c)) =
            (∑ j ∈ A, X₆ j (simSlotFin tm (.keyPhi c))) / (A.card : ℝ) := by
        intro c
        have hdef : out = (layer7Head tm).wO.mulVec fun r ↦
            (∑ j ∈ A, (layer7Head tm).wV.mulVec ((layer7Head tm).normed X₆ j) r) /
              (A.card : ℝ) :=
          attentionHead_apply_eq_wO_mulVec (layer7Head tm) X₆ hi_pos
        rw [hdef, (hout_from_avg _).1 c]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ hV_eval j (.inl c)
      have hdot_one :
          phiVec (traceQueryCell tm input T i.val) 0 * out (simSlotFin tm (.attPhi 0)) +
          phiVec (traceQueryCell tm input T i.val) 1 * out (simSlotFin tm (.attPhi 1)) = 1 := by
        rw [hall 0, hall 1]
        exact phiVec_dot_self _
      rw [hout_c 0, hout_c 1] at hdot_one
      have hsum_eq :
          ∑ j ∈ A,
            (phiVec (traceQueryCell tm input T i.val) 0 * X₆ j (simSlotFin tm (.keyPhi 0)) +
             phiVec (traceQueryCell tm input T i.val) 1 * X₆ j (simSlotFin tm (.keyPhi 1))) =
          (A.card : ℝ) := by
        have hre :
            phiVec (traceQueryCell tm input T i.val) 0 *
              ((∑ j ∈ A, X₆ j (simSlotFin tm (.keyPhi 0))) / (A.card : ℝ)) +
            phiVec (traceQueryCell tm input T i.val) 1 *
              ((∑ j ∈ A, X₆ j (simSlotFin tm (.keyPhi 1))) / (A.card : ℝ)) =
            (∑ j ∈ A,
              (phiVec (traceQueryCell tm input T i.val) 0 * X₆ j (simSlotFin tm (.keyPhi 0)) +
               phiVec (traceQueryCell tm input T i.val) 1 * X₆ j (simSlotFin tm (.keyPhi 1)))) /
              (A.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        rw [hre] at hdot_one
        exact (div_eq_one_iff_eq (ne_of_gt hA_pos)).mp hdot_one
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
      linarith

/-- Exact evaluation of Layers 7 through 11 from `StateAfterL6` to `StateAfterL11`. -/
theorem eval_layers_7_to_11 {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    (hv : ValidTrace tm input output T) (hS : S ≤ (fullTrace tm input output T).length)
    {X₆ : Fin S → Fin (simDim tm) → ℝ} (h6 : StateAfterL6 tm input output T X₆) :
    let X₁₁ := [tmLayer7 tm, tmLayer8 tm, tmLayer9 tm, tmLayer10 tm, tmLayer11 tm].foldl
      (fun X L ↦ L.apply X) X₆
    StateAfterL11 tm input output T X₁₁ := by
  classical
  intro X₁₁
  set X₇ := (tmLayer7 tm).apply X₆
  set X₈ := (tmLayer8 tm).apply X₇
  set X₉ := (tmLayer9 tm).apply X₈
  set X₁₀ := (tmLayer10 tm).apply X₉
  have hX₁₁_def : X₁₁ = (tmLayer11 tm).apply X₁₀ := rfl
  -- Layer 7: attention + mismatchNorm MLP.
  have hL7_mlp_only_mismatch : ∀ (v : Fin (simDim tm) → ℝ) (s : SimSlot Symbol tm.State),
      s ≠ .mismatchNorm → (l7FF tm).apply v (simSlotFin tm s) = 0 := by
    intro v s hs
    rw [FeedForwardBlock.apply_eq]
    have hb2 : (l7FF tm).b2 = 0 := rfl
    have hw2 : (l7FF tm).w2 = matOf (simSlotFin tm)
        (Fintype.equivFin (Fin (2 * Fintype.card (Fin 2)) × Bool))
        (fun slot _ ↦ if slot = .mismatchNorm then 1 else 0) := rfl
    rw [hb2, add_zero, hw2, matOf_mulVec]
    simp [hs]
  have hL7_mlp_mismatch : ∀ (v : Fin (simDim tm) → ℝ),
      let e4 := doubleEquiv (Fin 2)
      let d : Fin 2 → ℝ := fun c ↦ v (simSlotFin tm (.attPhi c)) - v (simSlotFin tm (.queryPhi c))
      (l7FF tm).apply v (simSlotFin tm .mismatchNorm) =
        ∑ r : Fin (2 * Fintype.card (Fin 2)), |layerNorm (balancedOfEquiv e4 d) r| := by
    intro v e4 d
    rw [FeedForwardBlock.apply_eq]
    have hproj : (l7FF tm).proj.mulVec v = balancedOfEquiv e4 d := by
      have h1 := balancedProj_mulVec e4 (simSlotFin tm)
        (fun c slot ↦ slotInd (.attPhi c) slot - slotInd (.queryPhi c) slot) v
      have h2 : (fun c ↦ ∑ slot, (slotInd (.attPhi c) slot - slotInd (.queryPhi c) slot) *
          v (simSlotFin tm slot)) = d := by
        ext c
        simp [d, sub_mul, Finset.sum_sub_distrib, sum_slotInd]
      simpa [l7FF, e4, h2] using h1
    have hb1 : (l7FF tm).b1 = 0 := rfl
    have hb2 : (l7FF tm).b2 = 0 := rfl
    have hw1 : (l7FF tm).w1 = matOf (Fintype.equivFin (Fin (2 * Fintype.card (Fin 2)) × Bool))
        (Equiv.refl _) (fun p r ↦ if r = p.1 then (if p.2 then 1 else -1) else 0) := rfl
    have hw2 : (l7FF tm).w2 = matOf (simSlotFin tm)
        (Fintype.equivFin (Fin (2 * Fintype.card (Fin 2)) × Bool))
        (fun slot _ ↦ if slot = .mismatchNorm then 1 else 0) := rfl
    rw [hproj, hb1, hb2, add_zero, add_zero, hw2, matOf_mulVec]
    simp only [↓reduceIte, one_mul, reluVec_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hw1, matOf_mulVec, matOf_mulVec]
    simp only [Equiv.refl_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    exact relu_add_relu_neg _
  have hX₇_other : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      (∀ c : Fin 2, s ≠ .attPhi c) → (∀ a : Option Symbol, s ≠ .attDelta a) →
      s ≠ .mismatchNorm → X₇ i (simSlotFin tm s) = X₆ i (simSlotFin tm s) := by
    intro i s h1 h2 h3
    have hstep : X₇ i = (X₆ i + (layer7Head tm).apply X₆ i) +
        (l7FF tm).apply (X₆ i + (layer7Head tm).apply X₆ i) :=
      singleHeadLayer_apply (layer7Head tm) (l7FF tm) X₆ i
    rw [hstep]
    change X₆ i (simSlotFin tm s) + (layer7Head tm).apply X₆ i (simSlotFin tm s) +
      (l7FF tm).apply _ (simSlotFin tm s) = _
    have hhead : (layer7Head tm).apply X₆ i (simSlotFin tm s) = 0 := by
      by_cases hi : 0 < i.val
      · have hwO_eq : (layer7Head tm).wO = matOf (simSlotFin tm)
            (Fintype.equivFin (L7HeadIdx Symbol)) l7WOEntry := rfl
        rw [attentionHead_apply_eq_wO_mulVec (layer7Head tm) X₆ hi, hwO_eq, matOf_mulVec]
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        rcases h with c | ⟨⟩ | a
        · simp [l7WOEntry, h1 c]
        · simp [l7WOEntry]
        · simp [l7WOEntry, h2 a]
      · have hi0 : i.val = 0 := by omega
        simp [(layer7Head tm).apply_zero X₆ hi0]
    rw [hhead, hL7_mlp_only_mismatch _ s h3, add_zero, add_zero]
  have hX₇_attDelta : ∀ (i : Fin S) (a : Option Symbol),
      X₇ i (simSlotFin tm (.attDelta a)) =
        (layer7Head tm).apply X₆ i (simSlotFin tm (.attDelta a)) := by
    intro i a
    have hstep : X₇ i = (X₆ i + (layer7Head tm).apply X₆ i) +
        (l7FF tm).apply (X₆ i + (layer7Head tm).apply X₆ i) :=
      singleHeadLayer_apply (layer7Head tm) (l7FF tm) X₆ i
    rw [hstep]
    change X₆ i (simSlotFin tm (.attDelta a)) +
      (layer7Head tm).apply X₆ i (simSlotFin tm (.attDelta a)) +
      (l7FF tm).apply _ (simSlotFin tm (.attDelta a)) = _
    rw [h6.attDelta_zero i a, hL7_mlp_only_mismatch _ (.attDelta a) (by simp), zero_add, add_zero]
  have hX₇_mismatch : ∀ (i : Fin S)
      (hnotEos : tokIsEos (traceTok tm input output T i.val) = false),
      let pw := priorWrites tm input output T i.val (traceQueryCell tm input T i.val)
      (pw.Nonempty → X₇ i (simSlotFin tm .mismatchNorm) = 0) ∧
      (pw = ∅ → (2 : ℝ) ≤ X₇ i (simSlotFin tm .mismatchNorm)) := by
    intro i hnotEos pw
    obtain ⟨hhead_other, hhead_ne, hhead_emp⟩ := eval_layer7Head hv hS h6 i hnotEos
    have hstep : X₇ i = (X₆ i + (layer7Head tm).apply X₆ i) +
        (l7FF tm).apply (X₆ i + (layer7Head tm).apply X₆ i) :=
      singleHeadLayer_apply (layer7Head tm) (l7FF tm) X₆ i
    set v₇ := X₆ i + (layer7Head tm).apply X₆ i
    have hm_eq : X₇ i (simSlotFin tm .mismatchNorm) =
        ∑ r : Fin (2 * Fintype.card (Fin 2)),
          |layerNorm (balancedOfEquiv (doubleEquiv (Fin 2))
            (fun c ↦ v₇ (simSlotFin tm (.attPhi c)) - v₇ (simSlotFin tm (.queryPhi c)))) r| := by
      rw [hstep]
      change X₆ i (simSlotFin tm .mismatchNorm) +
        (layer7Head tm).apply X₆ i (simSlotFin tm .mismatchNorm) +
        (l7FF tm).apply v₇ (simSlotFin tm .mismatchNorm) = _
      rw [h6.mismatchNorm_zero i, hhead_other .mismatchNorm (by simp) (by simp), zero_add, zero_add]
      exact hL7_mlp_mismatch v₇
    have hv₇_diff : ∀ c : Fin 2,
        v₇ (simSlotFin tm (.attPhi c)) - v₇ (simSlotFin tm (.queryPhi c)) =
          (layer7Head tm).apply X₆ i (simSlotFin tm (.attPhi c)) -
            phiVec (traceQueryCell tm input T i.val) c := by
      intro c
      change (X₆ i (simSlotFin tm (.attPhi c)) +
          (layer7Head tm).apply X₆ i (simSlotFin tm (.attPhi c))) -
        (X₆ i (simSlotFin tm (.queryPhi c)) +
          (layer7Head tm).apply X₆ i (simSlotFin tm (.queryPhi c))) = _
      rw [h6.attPhi_zero i c, zero_add, hhead_other (.queryPhi c) (by simp) (by simp), add_zero,
        h6.queryPhi i c, hnotEos]
      simp
    constructor
    · intro hne
      rw [hm_eq]
      have hd0 : (fun c : Fin 2 ↦
          v₇ (simSlotFin tm (.attPhi c)) - v₇ (simSlotFin tm (.queryPhi c))) = 0 := by
        ext c
        rw [hv₇_diff c, (hhead_ne hne).1 c, sub_self]
        rfl
      have hb0 : balancedOfEquiv (doubleEquiv (Fin 2))
          (fun c : Fin 2 ↦
            v₇ (simSlotFin tm (.attPhi c)) - v₇ (simSlotFin tm (.queryPhi c))) = 0 := by
        rw [hd0]
        ext r
        obtain ⟨p, rfl⟩ := (doubleEquiv (Fin 2)).surjective r
        cases p <;> simp [balancedOfEquiv_inl, balancedOfEquiv_inr]
      rw [hb0, layerNorm_zero]
      simp
    · intro hemp
      rw [hm_eq]
      obtain ⟨c0, hc0⟩ := hhead_emp hemp
      set d : Fin 2 → ℝ := fun c ↦ v₇ (simSlotFin tm (.attPhi c)) - v₇ (simSlotFin tm (.queryPhi c))
      have hd_pos : 0 < ∑ c : Fin 2, (d c) ^ 2 := by
        have hne0 : d c0 ≠ 0 := by
          rw [show d c0 = (layer7Head tm).apply X₆ i (simSlotFin tm (.attPhi c0)) -
            phiVec (traceQueryCell tm input T i.val) c0 from hv₇_diff c0]
          exact sub_ne_zero.mpr hc0
        have hsq_pos : 0 < (d c0) ^ 2 := sq_pos_of_ne_zero hne0
        have hle : (d c0) ^ 2 ≤ ∑ c : Fin 2, (d c) ^ 2 :=
          Finset.single_le_sum (fun c _ ↦ sq_nonneg (d c)) (Finset.mem_univ c0)
        linarith
      have hvar_ne : vecVar (balancedOfEquiv (doubleEquiv (Fin 2)) d) ≠ 0 := by
        have hmean : vecMean (balancedOfEquiv (doubleEquiv (Fin 2)) d) = 0 :=
          vecMean_eq_zero_of_sum_eq_zero (sum_balancedOfEquiv _ d)
        rw [vecVar_eq_div_of_mean_zero (by decide) hmean, sum_sq_balancedOfEquiv]
        exact ne_of_gt (by positivity)
      have hge := layerNorm_l1_norm_ge (by decide : 2 * Fintype.card (Fin 2) ≠ 0) hvar_ne
      have hsqrt4 : Real.sqrt ((2 * Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by
        have : ((2 * Fintype.card (Fin 2) : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      linarith
  -- Layer 8: matchBit.
  have hX₈_other : ∀ (i : Fin S)
      (_ : tokIsEos (traceTok tm input output T i.val) = false) (s : SimSlot Symbol tm.State),
      s ≠ .matchBit → X₈ i (simSlotFin tm s) = X₇ i (simSlotFin tm s) := by
    intro i hnotEos s hs
    have hstep : X₈ i = X₇ i +
        (signBitFF tm (fun c ↦ slotInd .constOne c - slotInd .mismatchNorm c) .matchBit).apply
          (X₇ i) := by
      simpa [X₈, tmLayer8] using mlpOnlyLayer_apply _ X₇ i
    rw [hstep]
    change X₇ i (simSlotFin tm s) + _ = _
    have h1 : X₇ i (simSlotFin tm .constOne) = 1 := by
      rw [hX₇_other i .constOne (by simp) (by simp) (by simp), h6.constOne i]
    have hf : ∑ c, (slotInd .constOne c - slotInd .mismatchNorm c) * X₇ i (simSlotFin tm c) =
        1 - X₇ i (simSlotFin tm .mismatchNorm) := by
      simp [sub_mul, Finset.sum_sub_distrib, sum_slotInd, h1]
    obtain ⟨hm_ne, hm_emp⟩ := hX₇_mismatch i hnotEos
    by_cases hne : (priorWrites tm input output T i.val (traceQueryCell tm input T i.val)).Nonempty
    · have hpos : (0 : ℝ) < 1 - X₇ i (simSlotFin tm .mismatchNorm) := by linarith [hm_ne hne]
      rw [(signBitFF_apply_pos tm _ .matchBit (X₇ i) hpos hf).2 s hs, add_zero]
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      have hneg : 1 - X₇ i (simSlotFin tm .mismatchNorm) < 0 := by linarith [hm_emp hemp]
      rw [signBitFF_apply_neg tm _ .matchBit (X₇ i) hneg hf s, add_zero]
  have hX₈_matchBit : ∀ (i : Fin S)
      (hnotEos : tokIsEos (traceTok tm input output T i.val) = false),
      let pw := priorWrites tm input output T i.val (traceQueryCell tm input T i.val)
      (pw.Nonempty → X₈ i (simSlotFin tm .matchBit) = 1) ∧
      (pw = ∅ → X₈ i (simSlotFin tm .matchBit) = 0) := by
    intro i hnotEos pw
    have hstep : X₈ i = X₇ i +
        (signBitFF tm (fun c ↦ slotInd .constOne c - slotInd .mismatchNorm c) .matchBit).apply
          (X₇ i) := by
      simpa [X₈, tmLayer8] using mlpOnlyLayer_apply _ X₇ i
    have h1 : X₇ i (simSlotFin tm .constOne) = 1 := by
      rw [hX₇_other i .constOne (by simp) (by simp) (by simp), h6.constOne i]
    have hmb0 : X₇ i (simSlotFin tm .matchBit) = 0 := by
      rw [hX₇_other i .matchBit (by simp) (by simp) (by simp), h6.matchBit_zero i]
    have hf : ∑ c, (slotInd .constOne c - slotInd .mismatchNorm c) * X₇ i (simSlotFin tm c) =
        1 - X₇ i (simSlotFin tm .mismatchNorm) := by
      simp [sub_mul, Finset.sum_sub_distrib, sum_slotInd, h1]
    obtain ⟨hm_ne, hm_emp⟩ := hX₇_mismatch i hnotEos
    constructor
    · intro hne
      rw [hstep]
      change X₇ i (simSlotFin tm .matchBit) + _ = 1
      rw [hmb0, zero_add]
      have hpos : (0 : ℝ) < 1 - X₇ i (simSlotFin tm .mismatchNorm) := by linarith [hm_ne hne]
      exact (signBitFF_apply_pos tm _ .matchBit (X₇ i) hpos hf).1
    · intro hemp
      rw [hstep]
      change X₇ i (simSlotFin tm .matchBit) + _ = 0
      rw [hmb0, zero_add]
      have hneg : 1 - X₇ i (simSlotFin tm .mismatchNorm) < 0 := by linarith [hm_emp hemp]
      exact signBitFF_apply_neg tm _ .matchBit (X₇ i) hneg hf .matchBit
  -- Layer 9: rawSym.
  have hX₉_other : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      (∀ a : Symbol, s ≠ .rawSym a) → X₉ i (simSlotFin tm s) = X₈ i (simSlotFin tm s) := by
    intro i s hs
    simp only [X₉, tmLayer9, mlpOnlyLayer_apply]
    change X₈ i (simSlotFin tm s) + FeedForwardBlock.apply _ (X₈ i) (simSlotFin tm s) = _
    rw [FeedForwardBlock.apply_eq]
    dsimp only
    rw [add_zero, matOf_mulVec]
    have h0 :
        ∑ a : Symbol, (if s = .rawSym a then (1 : ℝ) else 0) *
          reluVec ((matOf (Fintype.equivFin Symbol) (Fintype.equivFin (Option Symbol))
            fun s' a' ↦ if a' = some s' then
              Real.sqrt ((2 : ℝ) / (Fintype.card (Option Symbol) : ℝ)) else 0).mulVec
            (layerNorm ((matOf (Fintype.equivFin (Option Symbol)) (simSlotFin tm)
              fun a' slot ↦ slotInd (.attDelta a') slot).mulVec (X₈ i))) + 0)
            (Fintype.equivFin Symbol a) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [hs a]
    rw [h0, add_zero]
  have hX₉_rawSym : ∀ (i : Fin S)
      (hnotEos : tokIsEos (traceTok tm input output T i.val) = false),
      let pw := priorWrites tm input output T i.val (traceQueryCell tm input T i.val)
      (pw.Nonempty → ∀ s : Symbol,
        X₉ i (simSlotFin tm (.rawSym s)) =
          optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val))
            (some s)) ∧
      (pw = ∅ → ∀ s : Symbol,
        0 ≤ X₉ i (simSlotFin tm (.rawSym s)) ∧ X₉ i (simSlotFin tm (.rawSym s)) ≤ Real.sqrt 2) := by
    intro i hnotEos pw
    let eOpt := Fintype.equivFin (Option Symbol)
    let eSym := Fintype.equivFin Symbol
    let K : ℕ := Fintype.card (Option Symbol)
    have hKpos : 0 < K := Fintype.card_pos
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    set scale9 : ℝ := Real.sqrt ((2 : ℝ) / (K : ℝ))
    have hraw_eq : ∀ s : Symbol,
        X₉ i (simSlotFin tm (.rawSym s)) =
          relu (scale9 * layerNorm (fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r))))
            (eOpt (some s))) := by
      intro s
      have h0 : X₈ i (simSlotFin tm (.rawSym s)) = 0 := by
        rw [hX₈_other i hnotEos _ (by simp), hX₇_other i _ (by simp) (by simp) (by simp),
          h6.rawSym_zero i s]
      simp only [X₉, tmLayer9, mlpOnlyLayer_apply]
      change X₈ i (simSlotFin tm (.rawSym s)) +
        FeedForwardBlock.apply _ (X₈ i) (simSlotFin tm (.rawSym s)) = _
      rw [h0, zero_add, FeedForwardBlock.apply_eq]
      dsimp only
      rw [add_zero, add_zero, matOf_mulVec]
      have hproj : (matOf (Fintype.equivFin (Option Symbol)) (simSlotFin tm)
          fun a slot ↦ slotInd (.attDelta a) slot).mulVec (X₈ i) =
          fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r))) := by
        ext r
        obtain ⟨a, rfl⟩ := eOpt.surjective r
        rw [matOf_mulVec, sum_slotInd, Equiv.symm_apply_apply]
      rw [hproj]
      simp only [SimSlot.rawSym.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, reluVec_apply]
      congr 1
      rw [matOf_mulVec]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    constructor
    · intro hne s
      rw [hraw_eq s]
      obtain ⟨_, hhead_ne, _⟩ := eval_layer7Head hv hS h6 i hnotEos
      set aStar := traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)
      have hpw_pos : (0 : ℝ) < (pw.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hdelta : ∀ a : Option Symbol,
          X₈ i (simSlotFin tm (.attDelta a)) =
            (optSymOneHot aStar a - optSymOneHot none a) / (pw.card : ℝ) := by
        intro a
        rw [hX₈_other i hnotEos _ (by simp), hX₇_attDelta i a]
        exact (hhead_ne hne).2 a
      cases haStar : aStar with
      | none =>
        have hv0 : (fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r)))) = 0 := by
          ext r; simp [hdelta, haStar]
        rw [hv0, layerNorm_zero]
        simp [optSymOneHot_of_ne (Option.some_ne_none s).symm, relu_of_nonneg le_rfl]
      | some s₀ =>
        set v : Fin K → ℝ := fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r)))
        have hv_val : ∀ a : Option Symbol,
            v (eOpt a) = ((if some s₀ = a then (1 : ℝ) else 0) -
              (if none = a then 1 else 0)) / (pw.card : ℝ) := by
          intro a
          simp [v, hdelta, haStar, optSymOneHot_eq_ite]
        have hmean : ∑ r : Fin K, v r = 0 := by
          rw [← Equiv.sum_comp eOpt]
          simp_rw [hv_val, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
          simp [Finset.sum_ite_eq]
        have hsq : ∑ r : Fin K, (v r) ^ 2 = 2 / (pw.card : ℝ) ^ 2 := by
          rw [← Equiv.sum_comp eOpt]
          have hterm : ∀ a : Option Symbol,
              (v (eOpt a)) ^ 2 =
                (if some s₀ = a then (1 : ℝ) / (pw.card : ℝ) ^ 2 else 0) +
                (if none = a then (1 : ℝ) / (pw.card : ℝ) ^ 2 else 0) := by
            intro a
            rw [hv_val a]
            by_cases h1 : some s₀ = a
            · subst h1; simp
            · by_cases h2 : none = a
              · subst h2; simp [div_pow]
              · simp [h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        have hsq_pos : 0 < ∑ r : Fin K, (v r) ^ 2 := by rw [hsq]; positivity
        have hln := layerNorm_apply_of_mean_zero_of_sq_pos hKpos hmean hsq_pos (eOpt (some s))
        rw [hln, hsq, hv_val (some s)]
        have hstd : Real.sqrt (2 / (pw.card : ℝ) ^ 2 / (K : ℝ)) = scale9 / (pw.card : ℝ) := by
          have heq : 2 / (pw.card : ℝ) ^ 2 / (K : ℝ) = (2 / (K : ℝ)) / (pw.card : ℝ) ^ 2 := by ring
          rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hpw_pos)]
        rw [hstd]
        have hs9_pos : 0 < scale9 := Real.sqrt_pos.mpr (div_pos (by norm_num) hKR)
        by_cases hss : s₀ = s
        · subst hss
          have hcalc : scale9 * (((1 : ℝ) - 0) / (pw.card : ℝ) / (scale9 / (pw.card : ℝ))) = 1 := by
            have hpw_ne : (pw.card : ℝ) ≠ 0 := ne_of_gt hpw_pos
            have hs9_ne : scale9 ≠ 0 := ne_of_gt hs9_pos
            field_simp [hpw_ne, hs9_ne]
            ring
          simp only [↓reduceIte, reduceCtorEq]
          rw [hcalc, relu_of_nonneg (by norm_num), optSymOneHot_self]
        · have hne_opt : some s₀ ≠ some s := fun h ↦ hss (Option.some.inj h)
          simp only [Option.some.injEq, hss, ↓reduceIte, reduceCtorEq, sub_self, zero_div, mul_zero,
            relu_of_nonneg le_rfl, optSymOneHot_of_ne hne_opt]
    · intro _ s
      rw [hraw_eq s]
      constructor
      · exact relu_nonneg _
      · have hle := layerNorm_abs_le_sqrt
          (fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r)))) (eOpt (some s))
        have hval_le : layerNorm (fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r))))
            (eOpt (some s)) ≤ Real.sqrt (K : ℝ) := (le_abs_self _).trans hle
        have hmul : scale9 * layerNorm (fun r ↦ X₈ i (simSlotFin tm (.attDelta (eOpt.symm r))))
            (eOpt (some s)) ≤ Real.sqrt 2 := by
          have hs9_nonneg : 0 ≤ scale9 := Real.sqrt_nonneg _
          have h1 := mul_le_mul_of_nonneg_left hval_le hs9_nonneg
          have hprod : scale9 * Real.sqrt (K : ℝ) = Real.sqrt 2 := by
            rw [show scale9 = Real.sqrt ((2 : ℝ) / (K : ℝ)) from rfl,
              Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
              div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hKR))]
          linarith
        exact relu_le_of_le (Real.sqrt_nonneg 2) hmul
  -- Layer 10: scaledSym.
  have hX₁₀_other : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      (∀ a : Option Symbol, s ≠ .scaledSym a) →
        X₁₀ i (simSlotFin tm s) = X₉ i (simSlotFin tm s) := by
    intro i s hs
    simp only [X₁₀, tmLayer10, mlpOnlyLayer_apply]
    change X₉ i (simSlotFin tm s) + FeedForwardBlock.apply _ (X₉ i) (simSlotFin tm s) = _
    rw [FeedForwardBlock.apply_eq]
    dsimp only
    rw [add_zero, matOf_mulVec, Finset.sum_eq_zero, add_zero]
    intro h _
    rcases h with a | ⟨⟩
    · simp [l10W2Entry, hs (some a), hs none]
    · simp [l10W2Entry, hs none]
  have hX₁₀_scaled : ∀ (i : Fin S)
      (hnotEos : tokIsEos (traceTok tm input output T i.val) = false),
      ∃ c : ℝ, 0 < c ∧ ∀ a : Option Symbol,
        X₁₀ i (simSlotFin tm (.scaledSym a)) =
          c * optSymOneHot
            (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a := by
    intro i hnotEos
    set eN := doubleEquiv (L10NormIdx Symbol)
    set eFF := Fintype.equivFin (L10FFIdx Symbol)
    let u : L10NormIdx Symbol → ℝ := fun r ↦ ∑ c, l10Readout r c * X₉ i (simSlotFin tm c)
    have h1 : X₉ i (simSlotFin tm .constOne) = 1 := by
      rw [hX₉_other i _ (by simp), hX₈_other i hnotEos _ (by simp),
        hX₇_other i _ (by simp) (by simp) (by simp), h6.constOne i]
    have hu : ∀ r : L10NormIdx Symbol,
        u r = match r with
          | .inl s => X₉ i (simSlotFin tm (.rawSym s))
          | .inr false => X₉ i (simSlotFin tm .matchBit)
          | .inr true => 1 := by
      intro r
      rcases r with s | b
      · simp [u, l10Readout, sum_slotInd]
      · cases b <;> simp [u, l10Readout, sum_slotInd, h1]
    have hsq_pos : 0 < ∑ r : L10NormIdx Symbol, (u r) ^ 2 := by
      have hge : (u (.inr true)) ^ 2 ≤ ∑ r : L10NormIdx Symbol, (u r) ^ 2 :=
        Finset.single_le_sum (fun r _ ↦ sq_nonneg (u r))
          (Finset.mem_univ (Sum.inr true : L10NormIdx Symbol))
      rw [hu (.inr true)] at hge
      linarith
    set std10 : ℝ := Real.sqrt ((∑ r : L10NormIdx Symbol, (u r) ^ 2) /
      (Fintype.card (L10NormIdx Symbol) : ℝ))
    have hstd_pos : 0 < std10 :=
      Real.sqrt_pos.mpr (div_pos hsq_pos (Nat.cast_pos.mpr Fintype.card_pos))
    have hnorm : ∀ r : L10NormIdx Symbol,
        layerNorm (balancedOfEquiv eN u) (eN (.inl r)) = u r / std10 := by
      intro r
      exact layerNorm_balancedOfEquiv_inl eN hsq_pos r
    have hw1_inl : ∀ s : Symbol,
        (matOf eFF eN l10W1Entry).mulVec (layerNorm (balancedOfEquiv eN u)) (eFF (.inl s)) =
          (X₉ i (simSlotFin tm (.rawSym s)) +
            2 * X₉ i (simSlotFin tm .matchBit) - 5 / 2) / std10 := by
      intro s
      rw [matOf_mulVec, Fintype.sum_sum_type]
      simp only [l10W1Entry, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type,
        Fintype.sum_bool, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hnorm, hu]
      ring
    have hw1_inr :
        (matOf eFF eN l10W1Entry).mulVec (layerNorm (balancedOfEquiv eN u)) (eFF (.inr ())) =
          1 / (2 * std10) := by
      rw [matOf_mulVec, Fintype.sum_sum_type]
      simp only [l10W1Entry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fintype.sum_sum_type, Fintype.sum_bool, hnorm, hu]
      ring
    have hscaled_eval : ∀ a : Option Symbol,
        X₁₀ i (simSlotFin tm (.scaledSym a)) =
          match a with
          | some s =>
              relu ((X₉ i (simSlotFin tm (.rawSym s)) +
                2 * X₉ i (simSlotFin tm .matchBit) - 5 / 2) / std10)
          | none =>
              1 / (2 * std10) - ∑ s : Symbol,
                relu ((X₉ i (simSlotFin tm (.rawSym s)) +
                  2 * X₉ i (simSlotFin tm .matchBit) - 5 / 2) / std10) := by
      intro a
      have h0 : X₉ i (simSlotFin tm (.scaledSym a)) = 0 := by
        rw [hX₉_other i _ (by simp), hX₈_other i hnotEos _ (by simp),
          hX₇_other i _ (by simp) (by simp) (by simp), h6.scaledSym_zero i a]
      simp only [X₁₀, tmLayer10, mlpOnlyLayer_apply]
      change X₉ i (simSlotFin tm (.scaledSym a)) +
        FeedForwardBlock.apply _ (X₉ i) (simSlotFin tm (.scaledSym a)) = _
      rw [h0, zero_add, FeedForwardBlock.apply_eq, balancedProj_mulVec, add_zero, add_zero,
        matOf_mulVec (simSlotFin tm) eFF]
      simp only [reluVec_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      change (∑ s : Symbol, l10W2Entry (.scaledSym a) (.inl s) *
          relu ((matOf eFF eN l10W1Entry).mulVec
            (layerNorm (balancedOfEquiv eN u)) (eFF (.inl s)))) +
        l10W2Entry (.scaledSym a) (.inr ()) *
          relu ((matOf eFF eN l10W1Entry).mulVec
            (layerNorm (balancedOfEquiv eN u)) (eFF (.inr ()))) = _
      simp_rw [hw1_inl, hw1_inr]
      cases a with
      | some s =>
        simp only [l10W2Entry, SimSlot.scaledSym.injEq, Option.some.injEq, reduceCtorEq,
          ↓reduceIte, zero_mul, add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ]
      | none =>
        simp only [l10W2Entry, SimSlot.scaledSym.injEq, reduceCtorEq, ↓reduceIte, neg_one_mul,
          one_mul, Finset.sum_neg_distrib]
        rw [relu_of_nonneg (by positivity)]
        ring
    refine ⟨1 / (2 * std10), by positivity, ?_⟩
    set pw := priorWrites tm input output T i.val (traceQueryCell tm input T i.val)
    set aStar := traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)
    obtain ⟨hmb_ne, hmb_emp⟩ := hX₈_matchBit i hnotEos
    obtain ⟨hraw_ne, hraw_emp⟩ := hX₉_rawSym i hnotEos
    by_cases hne : pw.Nonempty
    · have hmb : X₉ i (simSlotFin tm .matchBit) = 1 := by
        rw [hX₉_other i _ (by simp)]; exact hmb_ne hne
      have hbranch : ∀ s : Symbol,
          relu ((X₉ i (simSlotFin tm (.rawSym s)) + 2 * X₉ i (simSlotFin tm .matchBit) - 5 / 2) /
              std10) =
            if aStar = some s then 1 / (2 * std10) else 0 := by
        intro s
        rw [hraw_ne hne s, hmb, optSymOneHot_eq_ite]
        change relu (((if aStar = some s then (1 : ℝ) else 0) + 2 * 1 - 5 / 2) / std10) = _
        by_cases hEq : aStar = some s
        · simp only [hEq, ↓reduceIte]
          have hval : ((1 : ℝ) + 2 * 1 - 5 / 2) / std10 = 1 / (2 * std10) := by ring
          rw [hval, relu_of_nonneg (by positivity)]
        · simp only [hEq, ↓reduceIte]
          have hneg : ((0 : ℝ) + 2 * 1 - 5 / 2) / std10 ≤ 0 := by
            have : ((0 : ℝ) + 2 * 1 - 5 / 2) = -(1 / 2) := by ring
            rw [this]
            exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hstd_pos)
          exact relu_of_nonpos hneg
      intro a
      rw [hscaled_eval a]
      cases a with
      | some s =>
        dsimp only
        rw [hbranch s, optSymOneHot_eq_ite]
        by_cases hEq : aStar = some s
        · simp [hEq]
        · simp [hEq]
      | none =>
        dsimp only
        simp_rw [hbranch]
        cases haStar : aStar with
        | none =>
          simp [optSymOneHot_self]
        | some s₀ =>
          have hsum1 : ∑ s : Symbol, (if some s₀ = some s then (1 : ℝ) / (2 * std10) else 0) =
              1 / (2 * std10) := by
            simp [Finset.sum_ite_eq]
          rw [hsum1, sub_self, optSymOneHot_of_ne (Option.some_ne_none s₀), mul_zero]
    · have hemp : pw = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hilt : i.val < (fullTrace tm input output T).length := Nat.lt_of_lt_of_le i.isLt hS
      have haStar_none : aStar = none :=
        (hv.telescoping_tape_sum hilt (traceQueryCell tm input T i.val)).1 hemp
      have hmb : X₉ i (simSlotFin tm .matchBit) = 0 := by
        rw [hX₉_other i _ (by simp)]; exact hmb_emp hemp
      have hbranch0 : ∀ s : Symbol,
          relu ((X₉ i (simSlotFin tm (.rawSym s)) + 2 * X₉ i (simSlotFin tm .matchBit) - 5 / 2) /
              std10) = 0 := by
        intro s
        have hle := (hraw_emp hemp s).2
        have hlt := sqrt_two_lt_three_halves
        have hnum : X₉ i (simSlotFin tm (.rawSym s)) + 2 * X₉ i (simSlotFin tm .matchBit) - 5 / 2 ≤
            0 := by
          rw [hmb]; linarith
        exact relu_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hstd_pos))
      intro a
      rw [hscaled_eval a, haStar_none]
      cases a with
      | some s =>
        dsimp only
        rw [hbranch0 s, optSymOneHot_of_ne (Option.some_ne_none s).symm, mul_zero]
      | none =>
        dsimp only
        simp_rw [hbranch0]
        simp [optSymOneHot_self]
  -- Layer 11: attSym.
  have hX₁₁_other : ∀ (i : Fin S) (s : SimSlot Symbol tm.State),
      (∀ a : Option Symbol, s ≠ .attSym a) → X₁₁ i (simSlotFin tm s) = X₁₀ i (simSlotFin tm s) := by
    intro i s hs
    rw [hX₁₁_def]
    simp only [tmLayer11, mlpOnlyLayer_apply]
    change X₁₀ i (simSlotFin tm s) + FeedForwardBlock.apply _ (X₁₀ i) (simSlotFin tm s) = _
    rw [FeedForwardBlock.apply_eq]
    dsimp only
    rw [add_zero, matOf_mulVec, Finset.sum_eq_zero, add_zero]
    intro a _
    simp [hs a]
  have hX₁₁_attSym : ∀ (i : Fin S)
      (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) (a : Option Symbol),
      X₁₁ i (simSlotFin tm (.attSym a)) =
        optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a := by
    intro i hnotEos a
    obtain ⟨c, hc_pos, hsc⟩ := hX₁₀_scaled i hnotEos
    let eN := doubleEquiv (Option Symbol)
    let K : ℕ := Fintype.card (Option Symbol)
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKR
    set aStar := traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)
    let u : Option Symbol → ℝ := fun b ↦ c * optSymOneHot aStar b
    have hproj_u :
        (fun b ↦ ∑ slot, slotInd (.scaledSym b) slot * X₁₀ i (simSlotFin tm slot)) = u := by
      ext b
      simp [u, sum_slotInd, hsc b]
    have hsq : ∑ b : Option Symbol, (u b) ^ 2 = c ^ 2 := by
      have h1 : ∀ b : Option Symbol, (u b) ^ 2 = c ^ 2 * (optSymOneHot aStar b) ^ 2 := by
        intro b; simp [u, mul_pow]
      simp_rw [h1, ← Finset.mul_sum, sum_optSymOneHot_sq, mul_one]
    have hsq_pos : 0 < ∑ b : Option Symbol, (u b) ^ 2 := by rw [hsq]; positivity
    have hln : ∀ b : Option Symbol,
        layerNorm (balancedOfEquiv eN u) (eN (.inl b)) =
          Real.sqrt (K : ℝ) * optSymOneHot aStar b := by
      intro b
      rw [layerNorm_balancedOfEquiv_inl eN hsq_pos b, hsq, Real.sqrt_div (sq_nonneg c),
        Real.sqrt_sq (le_of_lt hc_pos)]
      simp only [u, K]
      field_simp [ne_of_gt hc_pos, ne_of_gt hsqrtK_pos]
    have h0 : X₁₀ i (simSlotFin tm (.attSym a)) = 0 := by
      rw [hX₁₀_other i _ (by simp), hX₉_other i _ (by simp), hX₈_other i hnotEos _ (by simp),
        hX₇_other i _ (by simp) (by simp) (by simp), h6.attSym_zero i a]
    rw [hX₁₁_def]
    simp only [tmLayer11, mlpOnlyLayer_apply]
    change X₁₀ i (simSlotFin tm (.attSym a)) +
      FeedForwardBlock.apply _ (X₁₀ i) (simSlotFin tm (.attSym a)) = _
    rw [h0, zero_add, FeedForwardBlock.apply_eq]
    dsimp only
    rw [balancedProj_mulVec, hproj_u, add_zero, add_zero, matOf_mulVec]
    simp only [SimSlot.attSym.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, reluVec_apply]
    rw [matOf_mulVec, Fintype.sum_sum_type]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [show layerNorm (balancedOfEquiv (doubleEquiv (Option Symbol)) u)
          ((doubleEquiv (Option Symbol)) (.inl a)) =
          Real.sqrt (K : ℝ) * optSymOneHot aStar a from hln a]
    have hcancel : 1 / Real.sqrt (K : ℝ) * (Real.sqrt (K : ℝ) * optSymOneHot aStar a) =
        optSymOneHot aStar a := by
      field_simp [ne_of_gt hsqrtK_pos]
    rw [show (Fintype.card (Option Symbol) : ℝ) = (K : ℝ) from rfl, hcancel]
    have hnn : 0 ≤ optSymOneHot aStar a := by
      rw [optSymOneHot_eq_ite]; split_ifs <;> norm_num
    exact relu_of_nonneg hnn
  -- Assemble `StateAfterL11`.
  have hkeep : ∀ (i : Fin S)
      (_ : tokIsEos (traceTok tm input output T i.val) = false) (s : SimSlot Symbol tm.State),
      (∀ c : Fin 2, s ≠ .attPhi c) → (∀ a : Option Symbol, s ≠ .attDelta a) →
      s ≠ .mismatchNorm → s ≠ .matchBit → (∀ a : Symbol, s ≠ .rawSym a) →
      (∀ a : Option Symbol, s ≠ .scaledSym a) → (∀ a : Option Symbol, s ≠ .attSym a) →
      X₁₁ i (simSlotFin tm s) = X₆ i (simSlotFin tm s) := by
    intro i hnotEos s h1 h2 h3 h4 h5 h6' h7
    rw [hX₁₁_other i s h7, hX₁₀_other i s h6', hX₉_other i s h5, hX₈_other i hnotEos s h4,
      hX₇_other i s h1 h2 h3]
  refine
    { constOne := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.constOne i]
      isBOS := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.isBOS i]
      isInSym := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.isInSym i]
      isStepTok := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.isStepTok i]
      isEOS := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.isEOS i]
      isMoveStay := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.isMoveStay i]
      curState := fun i hne q ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.curState i q]
      newSym := fun i hne a ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.newSym i a]
      isPosOne := fun i hne ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.isPosOne i]
      attSym := hX₁₁_attSym
      trueSym_zero := fun i hne a ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.trueSym_zero i a]
      outLogit_zero := fun i hne v ↦ by
        rw [hkeep i hne _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          h6.outLogit_zero i v] }

end Layers7To11

end Papers.arxiv_2605_20531
