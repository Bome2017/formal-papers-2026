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

public import Papers.arxiv_2605_20531.TuringLayers7To11

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layers 12–13 and Unconditional Proof of Merrill–Sabharwal (2023) Theorem 2

This module completes the fixed-size decoder-only projected pre-norm Transformer `tmSimulator tm`
simulating any deterministic single-tape Turing machine `tm : Cslib.Turing.SingleTapeTM Symbol`:

- **Layer 12** (`tmLayer12`): selects the true tape symbol `trueSym` at `traceQueryCell` after the
  current token's write (handling `bos`, `inSym` at position `1`, in-place `stepTok`, and
  attention-retrieved `attSym` across five disjoint zero-bias ReLU branches).
- **Layer 13** (`tmLayer13`): finite lookup table mapping `(curState, trueSym, isEOS)` to exact
  one-hot next-token logits `outLogit`.
- **`tmSimulator`**: 13-layer fixed-size `ProjectedPreNormTransformer (SimVocab Symbol tm.State)`.
- **`merrill_sabharwal_tm_simulation`**: unconditional proof under standard Lean axioms that for
  any `tm : SingleTapeTM Symbol`, `tmSimulator tm` autoregressively simulates `tm` on every halting
  input `input` in `T ≤ t` chain-of-thought decoding steps followed by `output.length` output
  decoding steps and `.eos`.

## Main definitions

- `tmLayer12`, `tmLayer13`: final two MLP layers of the TM simulator.
- `tmSimulator`: the complete 13-layer fixed-size Transformer simulator.
- `simPrompt`, `simGenerated`: canonical prompt and generated trace lists.

## Main results

- `tmSimulator_predictsNext_trace`: exact next-token prediction at every post-prompt trace prefix.
- `merrill_sabharwal_tm_simulation`: unconditional formalization of Merrill & Sabharwal (2023)
  Theorem 2.

## References

- W. Merrill and A. Sabharwal, "The Expressive Power of Transformers with Chain of Thought",
  ICLR 2024 (arXiv:2310.07923), Theorem 2.
-/

public section

namespace Papers.arxiv_2605_20531

open scoped BigOperators
open Cslib.Turing

/-- Pre-norm index type for Layer 12 (`newSym`, `attSym`, and 5 signed/constant bits; squared
norm `7`). -/
abbrev L12NormIdx (Symbol : Type) := Option Symbol ⊕ Option Symbol ⊕ Fin 5

/-- Hidden unit index type for Layer 12 (`1` BOS blank branch + `4` symbol-selection branches). -/
abbrev L12FFIdx (Symbol : Type) := Unit ⊕ (Fin 4 × Option Symbol)

/-- Pre-norm index type for Layer 13 (`curState`, `trueSym`, `signedBit isEOS`, `constOne`;
squared norm `4`). -/
abbrev L13NormIdx (Symbol State : Type) := Option State ⊕ Option Symbol ⊕ Fin 2

/-- Hidden unit index type for Layer 13 (lookup table over `Option State × Option Symbol`). -/
abbrev L13FFIdx (Symbol State : Type) := Option State × Option Symbol

section Layers12And13

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Readout functional table for Layer 12's balanced pre-norm projection. -/
def l12Readout {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (r : L12NormIdx Symbol) : SimSlot Symbol State → ℝ :=
  match r with
  | .inl a => slotInd (.newSym a)
  | .inr (.inl a) => slotInd (.attSym a)
  | .inr (.inr k) =>
      match k with
      | ⟨0, _⟩ => signedBitFunctional .isBOS
      | ⟨1, _⟩ => signedBitFunctional .isInSym
      | ⟨2, _⟩ => signedBitFunctional .isPosOne
      | ⟨3, _⟩ => signedBitFunctional .isMoveStay
      | ⟨4, _⟩ => slotInd .constOne

private noncomputable def l12W1Entry [DecidableEq Symbol] (scale : ℝ)
    (h : L12FFIdx Symbol) (p : L12NormIdx Symbol ⊕ L12NormIdx Symbol) : ℝ :=
  match h, p with
  | .inl (), .inl (.inr (.inr k)) =>
      if k = 0 ∨ k = 4 then (1 / 2 : ℝ) * scale else 0
  | .inr (b, a), .inl (.inl a') =>
      if (b.val = 0 ∨ b.val = 1) ∧ a' = a then scale else 0
  | .inr (b, a), .inl (.inr (.inl a')) =>
      if (b.val = 2 ∨ b.val = 3) ∧ a' = a then scale else 0
  | .inr (b, _), .inl (.inr (.inr k)) =>
      if b.val = 0 then
        if k = 1 ∨ k = 2 then (1 / 2 : ℝ) * scale
        else if k = 4 then -scale
        else 0
      else if b.val = 1 then
        if k = 3 then (1 / 2 : ℝ) * scale
        else if k = 4 then -((1 / 2 : ℝ) * scale)
        else 0
      else if b.val = 2 then
        if k = 1 then (1 / 2 : ℝ) * scale
        else if k = 2 then -((1 / 2 : ℝ) * scale)
        else if k = 4 then -scale
        else 0
      else
        if k = 0 ∨ k = 1 ∨ k = 3 then -((1 / 2 : ℝ) * scale)
        else if k = 4 then -((3 / 2 : ℝ) * scale)
        else 0
  | _, _ => 0

private def l12W2Entry {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (slot : SimSlot Symbol State) (h : L12FFIdx Symbol) : ℝ :=
  match h with
  | .inl () => if slot = .trueSym none then 1 else 0
  | .inr (_, a) => if slot = .trueSym a then 1 else 0

/-- Layer 12: selects the true tape symbol `trueSym` at `traceQueryCell` after the current
token's write. -/
noncomputable def tmLayer12 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  let eSlot := simSlotFin tm
  let eN := doubleEquiv (L12NormIdx Symbol)
  let eFF := Fintype.equivFin (L12FFIdx Symbol)
  let scale : ℝ := Real.sqrt ((7 : ℝ) / (Fintype.card (L12NormIdx Symbol) : ℝ))
  let ff : FeedForwardBlock (simDim tm)
      (2 * Fintype.card (L12NormIdx Symbol)) (Fintype.card (L12FFIdx Symbol)) :=
    { proj := balancedProj eN eSlot l12Readout
      w1 := matOf eFF eN (l12W1Entry scale)
      b1 := 0
      w2 := matOf eSlot eFF l12W2Entry
      b2 := 0 }
  exact mlpOnlyLayer ff

/-- Readout functional table for Layer 13's balanced pre-norm projection. -/
def l13Readout {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (r : L13NormIdx Symbol State) : SimSlot Symbol State → ℝ :=
  match r with
  | .inl q => slotInd (.curState q)
  | .inr (.inl a) => slotInd (.trueSym a)
  | .inr (.inr k) =>
      if k = 0 then signedBitFunctional .isEOS else slotInd .constOne

private noncomputable def l13W1Entry {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (scale : ℝ) (h : L13FFIdx Symbol State)
    (p : L13NormIdx Symbol State ⊕ L13NormIdx Symbol State) : ℝ :=
  match h, p with
  | (q, _), .inl (.inl q') => if q' = q then scale else 0
  | (_, a), .inl (.inr (.inl a')) => if a' = a then scale else 0
  | (_, _), .inl (.inr (.inr k)) =>
      if k = 0 then -((1 / 2 : ℝ) * scale) else -((3 / 2 : ℝ) * scale)
  | _, _ => 0

private def l13W2Entry {State : Type} [DecidableEq Symbol] [DecidableEq State]
    (slot : SimSlot Symbol State) (h : L13FFIdx Symbol State) : ℝ :=
  if slot = .outLogit (targetNextTok h.1 h.2 false) then 1 else 0

/-- Layer 13: finite next-token lookup table mapping `(curState, trueSym, isEOS)` to exact
one-hot output logits `outLogit`. -/
noncomputable def tmLayer13 (tm : SingleTapeTM Symbol) : TransformerLayer (simDim tm) := by
  classical
  let eSlot := simSlotFin tm
  let eN := doubleEquiv (L13NormIdx Symbol tm.State)
  let eFF := Fintype.equivFin (L13FFIdx Symbol tm.State)
  let scale : ℝ := Real.sqrt ((4 : ℝ) / (Fintype.card (L13NormIdx Symbol tm.State) : ℝ))
  let ff : FeedForwardBlock (simDim tm)
      (2 * Fintype.card (L13NormIdx Symbol tm.State)) (Fintype.card (L13FFIdx Symbol tm.State)) :=
    { proj := balancedProj eN eSlot l13Readout
      w1 := matOf eFF eN (l13W1Entry scale)
      b1 := 0
      w2 := matOf eSlot eFF l13W2Entry
      b2 := 0 }
  exact mlpOnlyLayer ff

/-- The complete 13-layer fixed-size decoder-only projected pre-norm Transformer simulating
a deterministic single-tape Turing machine `tm`. Its dimension, layer count (`13`), and weights
depend solely on `tm` and are completely independent of input length or runtime. -/
noncomputable def tmSimulator (tm : SingleTapeTM Symbol) :
    ProjectedPreNormTransformer (SimVocab Symbol tm.State) := by
  classical
  refine
    { d := simDim tm
      embed := simEmbed tm
      layers :=
        [tmLayer1 tm, tmLayer2 tm, tmLayer3 tm, tmLayer4 tm, tmLayer5 tm, tmLayer6 tm,
         tmLayer7 tm, tmLayer8 tm, tmLayer9 tm, tmLayer10 tm, tmLayer11 tm, tmLayer12 tm,
         tmLayer13 tm]
      unembed := fun tok r ↦ if r = simSlotFin tm (.outLogit tok) then 1 else 0 }

/-- Canonical prompt encoding an input string `input : List Symbol` for `tmSimulator tm`. -/
@[expose] def simPrompt (tm : SingleTapeTM Symbol) (input : List Symbol) :
    List (SimVocab Symbol tm.State) :=
  .bos :: input.map .inSym

/-- Canonical generated sequence (`T` CoT step tokens + `output` tokens + `.eos`). -/
@[expose] def simGenerated (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    List (SimVocab Symbol tm.State) :=
  cotTokens tm input T ++ output.map .outSym ++ [.eos]

lemma simPrompt_length (tm : SingleTapeTM Symbol) (input : List Symbol) :
    (simPrompt tm input).length = 1 + input.length := by
  simp [simPrompt, Nat.add_comm]

lemma simGenerated_length (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    (simGenerated tm input output T).length = T + output.length + 1 := by
  simp [simGenerated, cotTokens_length]; omega

lemma simPrompt_append_simGenerated (tm : SingleTapeTM Symbol) (input output : List Symbol)
    (T : ℕ) :
    simPrompt tm input ++ simGenerated tm input output T = fullTrace tm input output T := by
  simp [simPrompt, simGenerated, fullTrace_eq_append]

lemma mem_simGenerated_iff (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ)
    (tok : SimVocab Symbol tm.State) :
    tok ∈ simGenerated tm input output T ↔
      tok ∈ cotTokens tm input T ∨ (∃ a ∈ output, tok = .outSym a) ∨ tok = .eos := by
  simp [simGenerated, eq_comm]

omit [Inhabited Symbol] [Fintype Symbol] in
private lemma optSymOneHot_eq_ite' [DecidableEq Symbol] (b a : Option Symbol) :
    optSymOneHot b a = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h; simp [optSymOneHot_self]
  · simp [optSymOneHot_of_ne h, h]

private lemma l12_branch_eval (bBos bIn bPos1 bStay : Bool) (vNew vAtt vNone : ℝ)
    (hNew : vNew = 0 ∨ vNew = 1) (hAtt : vAtt = 0 ∨ vAtt = 1) (hNone : vNone = 0 ∨ vNone = 1)
    (hdisj1 : ¬ (bBos = true ∧ bIn = true))
    (hdisj2 : ¬ (bBos = true ∧ bStay = true))
    (hdisj3 : ¬ (bIn = true ∧ bStay = true)) :
    (if bBos then vNone else 0) +
    relu (vNew + (if bIn then 1 else 0) + (if bPos1 then 1 else 0) - 2) +
    relu (vNew + (if bStay then 1 else 0) - 1) +
    relu (vAtt + (if bIn then 1 else 0) + (1 - (if bPos1 then 1 else 0)) - 2) +
    relu (vAtt + (1 - (if bBos then 1 else 0)) + (1 - (if bIn then 1 else 0)) +
      (1 - (if bStay then 1 else 0)) - 3) =
    if bBos then vNone
    else if bIn && bPos1 then vNew
    else if bStay then vNew
    else vAtt := by
  have h1 : relu 1 = 1 := relu_of_nonneg (by norm_num)
  have h0 : relu 0 = 0 := relu_of_nonneg (by norm_num)
  have hm1 : relu (-1) = 0 := relu_of_nonpos (by norm_num)
  have hm2 : relu (-2) = 0 := relu_of_nonpos (by norm_num)
  have hm3 : relu (-3) = 0 := relu_of_nonpos (by norm_num)
  cases bBos <;> cases bIn <;> cases bPos1 <;> cases bStay <;>
    (try exact absurd ⟨rfl, rfl⟩ hdisj1) <;>
    (try exact absurd ⟨rfl, rfl⟩ hdisj2) <;>
    (try exact absurd ⟨rfl, rfl⟩ hdisj3) <;>
    (rcases hNew with rfl | rfl <;> rcases hAtt with rfl | rfl <;> rcases hNone with rfl | rfl <;>
      norm_num [h1, h0, hm1, hm2, hm3])

/-- Exact evaluation of Layer 12 at any non-EOS trace position `i`. -/
private lemma eval_layer12_at {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    {X₁₁ : Fin S → Fin (simDim tm) → ℝ} (h11 : StateAfterL11 tm input output T X₁₁)
    (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false) :
    let X₁₂ := (tmLayer12 tm).apply X₁₁
    (∀ s : SimSlot Symbol tm.State, (∀ a : Option Symbol, s ≠ .trueSym a) →
      X₁₂ i (simSlotFin tm s) = X₁₁ i (simSlotFin tm s)) ∧
    (∀ a : Option Symbol,
      X₁₂ i (simSlotFin tm (.trueSym a)) =
        optSymOneHot (traceTrueSym tm input output T i.val) a) := by
  classical
  intro X₁₂
  set tok := traceTok tm input output T i.val
  set eN := doubleEquiv (L12NormIdx Symbol)
  set eFF := Fintype.equivFin (L12FFIdx Symbol)
  set scale : ℝ := Real.sqrt ((7 : ℝ) / (Fintype.card (L12NormIdx Symbol) : ℝ))
  let u : L12NormIdx Symbol → ℝ := fun r ↦ ∑ c, l12Readout r c * X₁₁ i (simSlotFin tm c)
  have h1 := h11.constOne i hnotEos
  have hu : ∀ r : L12NormIdx Symbol,
      u r = match r with
        | .inl a => X₁₁ i (simSlotFin tm (.newSym a))
        | .inr (.inl a) => X₁₁ i (simSlotFin tm (.attSym a))
        | .inr (.inr k) =>
            match k with
            | ⟨0, _⟩ => 2 * X₁₁ i (simSlotFin tm .isBOS) - 1
            | ⟨1, _⟩ => 2 * X₁₁ i (simSlotFin tm .isInSym) - 1
            | ⟨2, _⟩ => 2 * X₁₁ i (simSlotFin tm .isPosOne) - 1
            | ⟨3, _⟩ => 2 * X₁₁ i (simSlotFin tm .isMoveStay) - 1
            | ⟨4, _⟩ => 1 := by
    intro r
    rcases r with a | a | k
    · simp [u, l12Readout, sum_slotInd]
    · simp [u, l12Readout, sum_slotInd]
    · fin_cases k <;> simp [u, l12Readout, sum_signedBitFunctional, sum_slotInd, h1]
  have hbitSq : ∀ b : Bool, (2 * (if b then (1 : ℝ) else 0) - 1) ^ 2 = 1 := by
    intro b; cases b <;> norm_num
  have hsq7 : ∑ r : L12NormIdx Symbol, (u r) ^ 2 = 7 := by
    simp only [Fintype.sum_sum_type, hu]
    have hnew : ∑ a : Option Symbol, (X₁₁ i (simSlotFin tm (.newSym a))) ^ 2 = 1 := by
      simp_rw [h11.newSym i hnotEos]; exact sum_optSymOneHot_sq _
    have hatt : ∑ a : Option Symbol, (X₁₁ i (simSlotFin tm (.attSym a))) ^ 2 = 1 := by
      simp_rw [h11.attSym i hnotEos]; exact sum_optSymOneHot_sq _
    have h5 : ∑ k : Fin 5,
        (match k with
         | ⟨0, _⟩ => 2 * X₁₁ i (simSlotFin tm .isBOS) - 1
         | ⟨1, _⟩ => 2 * X₁₁ i (simSlotFin tm .isInSym) - 1
         | ⟨2, _⟩ => 2 * X₁₁ i (simSlotFin tm .isPosOne) - 1
         | ⟨3, _⟩ => 2 * X₁₁ i (simSlotFin tm .isMoveStay) - 1
         | ⟨4, _⟩ => (1 : ℝ)) ^ 2 = 5 := by
      rw [Fin.sum_univ_five]
      simp only [h11.isBOS i hnotEos, h11.isInSym i hnotEos, h11.isPosOne i hnotEos,
        h11.isMoveStay i hnotEos, hbitSq]
      split_ifs <;> norm_num
    rw [hnew, hatt, h5]
    norm_num
  have hnorm : ∀ r : L12NormIdx Symbol,
      scale * layerNorm (balancedOfEquiv eN u) (eN (.inl r)) = u r := by
    intro r
    simpa [scale] using scale_mul_layerNorm_balanced eN (S := 7) (by norm_num) hsq7 r
  have hw1_inl :
      (matOf eFF eN (l12W1Entry scale)).mulVec (layerNorm (balancedOfEquiv eN u)) (eFF (.inl ())) =
        X₁₁ i (simSlotFin tm .isBOS) := by
    rw [matOf_mulVec, Fintype.sum_sum_type]
    simp only [l12W1Entry, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Fintype.sum_sum_type]
    rw [Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, zero_mul,
      mul_assoc, hnorm, hu]
    ring
  have hw1_inr : ∀ (b : Fin 4) (a : Option Symbol),
      (matOf eFF eN (l12W1Entry scale)).mulVec (layerNorm (balancedOfEquiv eN u))
          (eFF (.inr (b, a))) =
        match b with
        | ⟨0, _⟩ => X₁₁ i (simSlotFin tm (.newSym a)) + X₁₁ i (simSlotFin tm .isInSym) +
            X₁₁ i (simSlotFin tm .isPosOne) - 2
        | ⟨1, _⟩ => X₁₁ i (simSlotFin tm (.newSym a)) + X₁₁ i (simSlotFin tm .isMoveStay) - 1
        | ⟨2, _⟩ => X₁₁ i (simSlotFin tm (.attSym a)) + X₁₁ i (simSlotFin tm .isInSym) +
            (1 - X₁₁ i (simSlotFin tm .isPosOne)) - 2
        | ⟨3, _⟩ => X₁₁ i (simSlotFin tm (.attSym a)) + (1 - X₁₁ i (simSlotFin tm .isBOS)) +
            (1 - X₁₁ i (simSlotFin tm .isInSym)) + (1 - X₁₁ i (simSlotFin tm .isMoveStay)) - 3 := by
    intro b a
    rw [matOf_mulVec, Fintype.sum_sum_type]
    simp only [l12W1Entry, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type]
    fin_cases b <;>
      (simp [Fin.sum_univ_five, ite_mul, mul_assoc, hnorm, hu]; ring)
  constructor
  · intro s hs
    simp only [X₁₂, tmLayer12, mlpOnlyLayer_apply]
    change X₁₁ i (simSlotFin tm s) + FeedForwardBlock.apply _ (X₁₁ i) (simSlotFin tm s) = _
    rw [FeedForwardBlock.apply_eq]
    dsimp only
    rw [add_zero, matOf_mulVec, Finset.sum_eq_zero, add_zero]
    intro h _
    rcases h with ⟨⟩ | ⟨_, a⟩
    · simp [l12W2Entry, hs none]
    · simp [l12W2Entry, hs a]
  · intro a
    simp only [X₁₂, tmLayer12, mlpOnlyLayer_apply]
    change X₁₁ i (simSlotFin tm (.trueSym a)) +
      FeedForwardBlock.apply _ (X₁₁ i) (simSlotFin tm (.trueSym a)) = _
    rw [h11.trueSym_zero i hnotEos a, zero_add, FeedForwardBlock.apply_eq]
    dsimp only
    rw [balancedProj_mulVec, add_zero, add_zero, matOf_mulVec (simSlotFin tm) eFF]
    simp only [reluVec_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_prod_type]
    change l12W2Entry (.trueSym a) (.inl ()) *
        relu ((matOf eFF eN (l12W1Entry scale)).mulVec
          (layerNorm (balancedOfEquiv eN u)) (eFF (.inl ()))) +
      ∑ b : Fin 4, ∑ a' : Option Symbol,
        l12W2Entry (.trueSym a) (.inr (b, a')) *
          relu ((matOf eFF eN (l12W1Entry scale)).mulVec
            (layerNorm (balancedOfEquiv eN u)) (eFF (.inr (b, a')))) = _
    simp_rw [hw1_inl, hw1_inr]
    have hsum_inr :
        ∑ b : Fin 4, ∑ a' : Option Symbol,
          l12W2Entry (State := tm.State) (.trueSym a) (.inr (b, a')) *
            relu (match b with
              | ⟨0, _⟩ => X₁₁ i (simSlotFin tm (.newSym a')) + X₁₁ i (simSlotFin tm .isInSym) +
                  X₁₁ i (simSlotFin tm .isPosOne) - 2
              | ⟨1, _⟩ => X₁₁ i (simSlotFin tm (.newSym a')) +
                  X₁₁ i (simSlotFin tm .isMoveStay) - 1
              | ⟨2, _⟩ => X₁₁ i (simSlotFin tm (.attSym a')) + X₁₁ i (simSlotFin tm .isInSym) +
                  (1 - X₁₁ i (simSlotFin tm .isPosOne)) - 2
              | ⟨3, _⟩ => X₁₁ i (simSlotFin tm (.attSym a')) + (1 - X₁₁ i (simSlotFin tm .isBOS)) +
                  (1 - X₁₁ i (simSlotFin tm .isInSym)) +
                  (1 - X₁₁ i (simSlotFin tm .isMoveStay)) - 3) =
        relu (X₁₁ i (simSlotFin tm (.newSym a)) + X₁₁ i (simSlotFin tm .isInSym) +
            X₁₁ i (simSlotFin tm .isPosOne) - 2) +
        relu (X₁₁ i (simSlotFin tm (.newSym a)) + X₁₁ i (simSlotFin tm .isMoveStay) - 1) +
        relu (X₁₁ i (simSlotFin tm (.attSym a)) + X₁₁ i (simSlotFin tm .isInSym) +
            (1 - X₁₁ i (simSlotFin tm .isPosOne)) - 2) +
        relu (X₁₁ i (simSlotFin tm (.attSym a)) + (1 - X₁₁ i (simSlotFin tm .isBOS)) +
            (1 - X₁₁ i (simSlotFin tm .isInSym)) +
            (1 - X₁₁ i (simSlotFin tm .isMoveStay)) - 3) := by
      rw [Fin.sum_univ_four]
      simp only [l12W2Entry, SimSlot.trueSym.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hsum_inr]
    simp only [l12W2Entry, SimSlot.trueSym.injEq]
    rw [h11.isBOS i hnotEos, h11.isInSym i hnotEos, h11.isPosOne i hnotEos,
      h11.isMoveStay i hnotEos, h11.newSym i hnotEos a, h11.attSym i hnotEos a, traceTrueSym_eq]
    have hbos_term :
        (if a = none then (1 : ℝ) else 0) * relu (if tokIsBos tok then 1 else 0) =
          if tokIsBos tok then optSymOneHot none a else 0 := by
      rw [optSymOneHot_eq_ite']
      cases tokIsBos tok
      · simp [relu_of_nonneg le_rfl]
      · simp only [↓reduceIte, relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one]
        by_cases ha : a = none <;> simp [ha, eq_comm]
    have hpos1 : (if i.val = 1 then (1 : ℝ) else 0) = if decide (i.val = 1) then 1 else 0 := by
      simp
    have htok_eq : traceTok tm input output T i.val = tok := rfl
    simp only [htok_eq]
    rw [hbos_term, hpos1]
    have hnew01 :
        optSymOneHot (tokNewSym tm tok) a = 0 ∨ optSymOneHot (tokNewSym tm tok) a = 1 := by
      rw [optSymOneHot_eq_ite']; split_ifs <;> simp
    have hatt01 :
        optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a = 0 ∨
        optSymOneHot
          (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a = 1 := by
      rw [optSymOneHot_eq_ite']; split_ifs <;> simp
    have hnone01 : optSymOneHot none a = 0 ∨ optSymOneHot none a = 1 := by
      rw [optSymOneHot_eq_ite']; split_ifs <;> simp
    have hdisj1 : ¬ (tokIsBos tok = true ∧ tokIsInSym tok = true) := by
      cases tok <;> simp
    have hdisj2 : ¬ (tokIsBos tok = true ∧
        (tokIsStepTok tok && decide (tokDelta tm tok = 0)) = true) := by
      cases tok <;> simp
    have hdisj3 : ¬ (tokIsInSym tok = true ∧
        (tokIsStepTok tok && decide (tokDelta tm tok = 0)) = true) := by
      cases tok <;> simp
    have heval := l12_branch_eval (tokIsBos tok) (tokIsInSym tok) (decide (i.val = 1))
      (tokIsStepTok tok && decide (tokDelta tm tok = 0))
      (optSymOneHot (tokNewSym tm tok) a)
      (optSymOneHot (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a)
      (optSymOneHot none a) hnew01 hatt01 hnone01 hdisj1 hdisj2 hdisj3
    have hrhs :
        optSymOneHot (if tokIsBos tok = true then none
          else if (tokIsInSym tok && decide (i.val = 1)) = true then tokNewSym tm tok
          else if (tokIsStepTok tok && decide (tokDelta tm tok = 0)) = true then tokNewSym tm tok
          else traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a =
        if tokIsBos tok = true then optSymOneHot none a
        else if (tokIsInSym tok && decide (i.val = 1)) = true then optSymOneHot (tokNewSym tm tok) a
        else if (tokIsStepTok tok && decide (tokDelta tm tok = 0)) = true then
          optSymOneHot (tokNewSym tm tok) a
        else optSymOneHot
          (traceTapeBefore tm input T i.val (traceQueryCell tm input T i.val)) a := by
      split_ifs <;> rfl
    rw [hrhs, ← heval]
    ring

/-- Exact evaluation of Layer 13 at any non-EOS trace position `i`. -/
private lemma eval_layer13_at {tm : SingleTapeTM Symbol} {input output : List Symbol} {T S : ℕ}
    {X₁₁ : Fin S → Fin (simDim tm) → ℝ} (h11 : StateAfterL11 tm input output T X₁₁)
    (i : Fin S) (hnotEos : tokIsEos (traceTok tm input output T i.val) = false)
    (v : SimVocab Symbol tm.State) :
    let X₁₂ := (tmLayer12 tm).apply X₁₁
    let X₁₃ := (tmLayer13 tm).apply X₁₂
    X₁₃ i (simSlotFin tm (.outLogit v)) =
      (by classical
          exact if v = targetNextTok (tokNextState tm (traceTok tm input output T i.val))
              (traceTrueSym tm input output T i.val) false then 1 else 0) := by
  classical
  intro X₁₂ X₁₃
  obtain ⟨h12_other, h12_true⟩ := eval_layer12_at h11 i hnotEos
  change ∀ s : SimSlot Symbol tm.State, (∀ a : Option Symbol, s ≠ .trueSym a) →
    X₁₂ i (simSlotFin tm s) = X₁₁ i (simSlotFin tm s) at h12_other
  change ∀ a : Option Symbol,
    X₁₂ i (simSlotFin tm (.trueSym a)) =
      optSymOneHot (traceTrueSym tm input output T i.val) a at h12_true
  set eN := doubleEquiv (L13NormIdx Symbol tm.State)
  set eFF := Fintype.equivFin (L13FFIdx Symbol tm.State)
  set scale : ℝ := Real.sqrt ((4 : ℝ) / (Fintype.card (L13NormIdx Symbol tm.State) : ℝ))
  let u : L13NormIdx Symbol tm.State → ℝ :=
    fun r ↦ ∑ c, l13Readout r c * X₁₂ i (simSlotFin tm c)
  have h1 : X₁₂ i (simSlotFin tm .constOne) = 1 := by
    rw [h12_other _ (by simp), h11.constOne i hnotEos]
  have heos : X₁₂ i (simSlotFin tm .isEOS) = 0 := by
    rw [h12_other _ (by simp), h11.isEOS i hnotEos, hnotEos]; simp
  have hcur : ∀ q : Option tm.State,
      X₁₂ i (simSlotFin tm (.curState q)) =
        if tokNextState tm (traceTok tm input output T i.val) = q then 1 else 0 := by
    intro q
    rw [h12_other _ (by simp), h11.curState i hnotEos q]
  have hu : ∀ r : L13NormIdx Symbol tm.State,
      u r = match r with
        | .inl q => X₁₂ i (simSlotFin tm (.curState q))
        | .inr (.inl a) => X₁₂ i (simSlotFin tm (.trueSym a))
        | .inr (.inr k) => if k = 0 then -1 else 1 := by
    intro r
    rcases r with q | a | k
    · simp [u, l13Readout, sum_slotInd]
    · simp [u, l13Readout, sum_slotInd]
    · fin_cases k
      · simp [u, l13Readout, sum_signedBitFunctional, heos, h1]
      · simp [u, l13Readout, sum_slotInd, h1]
  have hsq4 : ∑ r : L13NormIdx Symbol tm.State, (u r) ^ 2 = 4 := by
    simp only [Fintype.sum_sum_type, hu]
    have hq : ∑ q : Option tm.State, (X₁₂ i (simSlotFin tm (.curState q))) ^ 2 = 1 := by
      simp_rw [hcur]
      have hterm : ∀ q : Option tm.State,
          ((if tokNextState tm (traceTok tm input output T i.val) = q then (1 : ℝ) else 0)) ^ 2 =
            if tokNextState tm (traceTok tm input output T i.val) = q then 1 else 0 := by
        intro q; split_ifs <;> norm_num
      simp_rw [hterm]
      simp [Finset.sum_ite_eq]
    have ha : ∑ a : Option Symbol, (X₁₂ i (simSlotFin tm (.trueSym a))) ^ 2 = 1 := by
      simp_rw [h12_true]; exact sum_optSymOneHot_sq _
    have h2 : ∑ k : Fin 2, (if k = 0 then (-1 : ℝ) else 1) ^ 2 = 2 := by
      rw [Fin.sum_univ_two]; norm_num
    rw [hq, ha, h2]
    norm_num
  have hnorm : ∀ r : L13NormIdx Symbol tm.State,
      scale * layerNorm (balancedOfEquiv eN u) (eN (.inl r)) = u r := by
    intro r
    simpa [scale] using scale_mul_layerNorm_balanced eN (S := 4) (by norm_num) hsq4 r
  have hw1 : ∀ (q : Option tm.State) (a : Option Symbol),
      (matOf eFF eN (l13W1Entry scale)).mulVec (layerNorm (balancedOfEquiv eN u)) (eFF (q, a)) =
        X₁₂ i (simSlotFin tm (.curState q)) + X₁₂ i (simSlotFin tm (.trueSym a)) - 1 := by
    intro q a
    rw [matOf_mulVec, Fintype.sum_sum_type]
    simp only [l13W1Entry, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type,
      ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, mul_assoc, neg_mul, hnorm, hu]
    ring
  have hout0 : X₁₂ i (simSlotFin tm (.outLogit v)) = 0 := by
    rw [h12_other _ (by simp), h11.outLogit_zero i hnotEos v]
  simp only [X₁₃, tmLayer13, mlpOnlyLayer_apply]
  change X₁₂ i (simSlotFin tm (.outLogit v)) +
    FeedForwardBlock.apply _ (X₁₂ i) (simSlotFin tm (.outLogit v)) = _
  rw [hout0, zero_add, FeedForwardBlock.apply_eq]
  dsimp only
  rw [balancedProj_mulVec, add_zero, add_zero, matOf_mulVec (simSlotFin tm) eFF]
  simp only [reluVec_apply]
  change ∑ p : Option tm.State × Option Symbol,
    l13W2Entry (.outLogit v) p *
      relu ((matOf eFF eN (l13W1Entry scale)).mulVec
        (layerNorm (balancedOfEquiv eN u)) (eFF p)) = _
  set qStar := tokNextState tm (traceTok tm input output T i.val)
  set aStar := traceTrueSym tm input output T i.val
  rw [Finset.sum_eq_single (qStar, aStar)]
  · rw [hw1 qStar aStar, hcur qStar, h12_true aStar, optSymOneHot_self]
    simp [l13W2Entry, relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  · intro p _ hp
    rw [hw1 p.1 p.2, hcur p.1, h12_true p.2, optSymOneHot_eq_ite']
    have hle : (if qStar = p.1 then (1 : ℝ) else 0) + (if aStar = p.2 then 1 else 0) - 1 ≤ 0 := by
      by_cases h1' : qStar = p.1
      · by_cases h2' : aStar = p.2
        · exact (hp (Prod.ext h1'.symm h2'.symm)).elim
        · simp [h1', h2']
      · split_ifs <;> norm_num
    rw [relu_of_nonpos hle, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact next-token prediction of `tmSimulator tm` on every post-prompt prefix of a valid halting
Turing machine trace. -/
theorem tmSimulator_predictsNext_trace {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T r : ℕ} (hv : ValidTrace tm input output T)
    (hr1 : input.length ≤ r) (hr2 : r + 1 < (fullTrace tm input output T).length) :
    (tmSimulator tm).PredictsNext
      ((fullTrace tm input output T).take (r + 1))
      (traceTok tm input output T (r + 1)) := by
  classical
  set seq := (fullTrace tm input output T).take (r + 1)
  have hlen : seq.length = r + 1 := by
    simp [seq, List.length_take, Nat.min_eq_left (Nat.le_of_lt hr2)]
  have hpos : 0 < seq.length := by omega
  refine ⟨hpos, ?_⟩
  have hS : seq.length ≤ (fullTrace tm input output T).length := by omega
  have hX₀ : (fun j : Fin seq.length ↦ (tmSimulator tm).embed (seq.get j)) =
      (fun j : Fin seq.length ↦ simEmbed tm (traceTok tm input output T j.val)) := by
    ext j k
    have hj : j.val < (fullTrace tm input output T).length := Nat.lt_of_lt_of_le j.isLt hS
    have hget : seq.get j = traceTok tm input output T j.val := by
      rw [traceTok_eq_getElem _ _ _ _ _ hj]
      simp [seq]
    rw [hget]
    rfl
  set X₀ : Fin seq.length → Fin (simDim tm) → ℝ :=
    fun j ↦ simEmbed tm (traceTok tm input output T j.val)
  set X₆ := [tmLayer1 tm, tmLayer2 tm, tmLayer3 tm, tmLayer4 tm, tmLayer5 tm, tmLayer6 tm].foldl
    (fun X L ↦ L.apply X) X₀
  set X₁₁ := [tmLayer7 tm, tmLayer8 tm, tmLayer9 tm, tmLayer10 tm, tmLayer11 tm].foldl
    (fun X L ↦ L.apply X) X₆
  set X₁₂ := (tmLayer12 tm).apply X₁₁
  set X₁₃ := (tmLayer13 tm).apply X₁₂
  have hfwd : (tmSimulator tm).forward seq = X₁₃ := by
    rw [ProjectedPreNormTransformer.forward_eq, hX₀]
    rfl
  have h6 : StateAfterL6 tm input output T X₆ := eval_layers_1_to_6 hv hS
  have h11 : StateAfterL11 tm input output T X₁₁ := eval_layers_7_to_11 hv hS h6
  let lastIdx : Fin seq.length := ⟨seq.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hlast_val : lastIdx.val = r := by simp [lastIdx, hlen]
  have hnotEos : tokIsEos (traceTok tm input output T lastIdx.val) = false := by
    rw [hlast_val]
    have hlt_full : r + 1 < 1 + input.length + T + output.length + 1 := by
      simpa [fullTrace_length] using hr2
    by_cases h0 : r = 0
    · subst h0; rw [traceTok_zero]; simp
    · by_cases h1 : r ≤ input.length
      · rw [traceTok_inSym tm input output T r (by omega) h1]; simp
      · by_cases h2 : r ≤ input.length + T
        · rw [traceTok_cot tm input output T r (by omega) h2]
          obtain ⟨q, _, hcot⟩ := hv.cotTokAt_eq (s := r - input.length - 1) (by omega)
          rw [hcot]; simp
        · rw [traceTok_outSym tm input output T r (by omega) (by omega)]; simp
  have hlogit : ∀ tok : SimVocab Symbol tm.State,
      (tmSimulator tm).logits seq hpos tok =
        if tok = traceTok tm input output T (r + 1) then 1 else 0 := by
    intro tok
    rw [ProjectedPreNormTransformer.logits_eq, hfwd]
    change ∑ x : Fin (simDim tm),
      (if x = simSlotFin tm (.outLogit tok) then (1 : ℝ) else 0) * X₁₃ lastIdx x = _
    rw [Finset.sum_eq_single (simSlotFin tm (.outLogit tok))]
    · simp only [↓reduceIte, one_mul]
      have h13 : X₁₃ lastIdx (simSlotFin tm (.outLogit tok)) =
          if tok = targetNextTok (tokNextState tm (traceTok tm input output T lastIdx.val))
            (traceTrueSym tm input output T lastIdx.val) false then 1 else 0 :=
        eval_layer13_at h11 lastIdx hnotEos tok
      rw [h13, hlast_val]
      have hnext := hv.trace_next_token_spec hr1 hr2
      have hnotEos' : tokIsEos (traceTok tm input output T r) = false := hlast_val ▸ hnotEos
      rw [hnotEos'] at hnext
      rw [← hnext]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  intro tok hne
  rw [hlogit tok, hlogit (traceTok tm input output T (r + 1))]
  simp [hne]

/-- **Merrill & Sabharwal (2023), Theorem 2** (unconditionally proved under standard Lean axioms):
for any deterministic single-tape Turing machine `tm : Cslib.Turing.SingleTapeTM Symbol`, the
fixed-size 13-layer decoder-only projected pre-norm Transformer `tmSimulator tm` simulates `tm`
on every halting input `input` with output `output` and step bound `t`: there exists `T ≤ t` such
that starting from the prompt `[.bos] ++ input.map .inSym` (length `1 + input.length`),
`tmSimulator tm` autoregressively generates `T` chain-of-thought step tokens followed by
`output.map .outSym` and `.eos`, with total autoregressive context length at most
`1 + input.length + t + output.length + 1`. -/
theorem merrill_sabharwal_tm_simulation (tm : SingleTapeTM Symbol)
    {input output : List Symbol} {t : ℕ}
    (hrun : tm.OutputsWithinTime input output t) :
    ∃ T : ℕ, T ≤ t ∧
      (tmSimulator tm).Generates (simPrompt tm input) (simGenerated tm input output T) ∧
      (simPrompt tm input ++ simGenerated tm input output T).length ≤
        1 + input.length + t + output.length + 1 := by
  obtain ⟨T, hTle, hrel⟩ := hrun
  have hv : ValidTrace tm input output T := validTrace_of_relatesInSteps tm input output hrel
  refine ⟨T, hTle, ?_, ?_⟩
  · intro k hk
    have hprompt_gen :
        simPrompt tm input ++ (simGenerated tm input output T).take k =
          (fullTrace tm input output T).take (input.length + k + 1) := by
      rw [← simPrompt_append_simGenerated, List.take_append]
      have hplen : (simPrompt tm input).length = 1 + input.length := simPrompt_length tm input
      have hle : (simPrompt tm input).length ≤ input.length + k + 1 := by omega
      rw [List.take_of_length_le hle, hplen]
      have hsub : input.length + k + 1 - (1 + input.length) = k := by omega
      rw [hsub]
    have hget : (simGenerated tm input output T)[k]'hk =
        traceTok tm input output T (input.length + k + 1) := by
      have hlt : input.length + k + 1 < (fullTrace tm input output T).length := by
        rw [fullTrace_length]
        rw [simGenerated_length] at hk
        omega
      rw [traceTok_eq_getElem _ _ _ _ _ hlt]
      have heq : fullTrace tm input output T =
          simPrompt tm input ++ simGenerated tm input output T :=
        (simPrompt_append_simGenerated tm input output T).symm
      have hplen : (simPrompt tm input).length = 1 + input.length := simPrompt_length tm input
      have hidx : (fullTrace tm input output T)[input.length + k + 1]'hlt =
          (simGenerated tm input output T)[k]'hk := by
        simp only [heq]
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      exact hidx.symm
    rw [hprompt_gen, hget]
    have hr2 : input.length + k + 1 < (fullTrace tm input output T).length := by
      rw [fullTrace_length]
      rw [simGenerated_length] at hk
      omega
    exact tmSimulator_predictsNext_trace hv (by omega) hr2
  · rw [simPrompt_append_simGenerated, fullTrace_length]
    omega

end Layers12And13

end Papers.arxiv_2605_20531
