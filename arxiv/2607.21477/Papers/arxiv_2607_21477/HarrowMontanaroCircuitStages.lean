module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21477.HarrowMontanaroCircuitDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Stage Semantics for the Harrow–Montanaro Simulator Circuit

Exact computational-basis semantics of the classical stages (Stages 2, 4, and 6) of
`hmSimulatorFamily` for Section 7 (`prop:hm-improved-parameter`) of *An Optimal Analysis of the
Product Test* (`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.swapBlocks`: blockwise swap on `k * p`-bit strings controlled by a
  `k`-bit mask.
* `Papers.arxiv_2607_21477.hmBits`: canonical basis-string layout of the simulator register.

## Main results

* `Papers.arxiv_2607_21477.classicalRun_hmBlockCSwapCodes`: exact action of Stage 2 (controlled
  blockwise SWAP between the two Merlin registers).
* `Papers.arxiv_2607_21477.classicalRun_hmRouteCodes`: exact action of Stage 4 (input copy,
  random-Merlin selection, and witness routing into the shifted verifier register).
* `Papers.arxiv_2607_21477.classicalRun_hmFinalCodes_accepting`: exact acceptance predicate of
  Stage 6 (product-test AND check and branch selection).
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Cslib Cslib.Quantum

/-! ### Exact classical semantics of Stages 2, 4, and 6 -/

/-- Swap block `j` between `w₁` and `w₂` wherever `r j = true`. -/
def swapBlocks {k p : ℕ} (r : Fin k → Bool) (w₁ w₂ : Fin (k * p) → Bool) :
    Fin (k * p) → Bool :=
  BitString.blocksEquiv.symm fun j => if r j then BitString.block w₂ j else BitString.block w₁ j

theorem block_swapBlocks {k p : ℕ} (r : Fin k → Bool) (w₁ w₂ : Fin (k * p) → Bool) (j : Fin k) :
    BitString.block (swapBlocks r w₁ w₂) j =
      if r j then BitString.block w₂ j else BitString.block w₁ j := by
  simp [swapBlocks]

theorem swapBlocks_involutive {k p : ℕ} (r : Fin k → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) :
    swapBlocks r (swapBlocks r w₁ w₂) (swapBlocks r w₂ w₁) = w₁ := by
  apply (BitString.blocksEquiv (m := k) (k := p)).injective
  ext j t
  simp only [BitString.blocksEquiv_apply, swapBlocks, BitString.block_blocksEquiv_symm]
  cases r j <;> rfl

/-- Canonical register basis string parameterized by its active fields. -/
def hmBits {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool) :
    Fin (hmWidth n p k W) → Bool :=
  let M := k * p
  let O := n + 2 * M
  let B := O + W
  fun i =>
    if h1 : (i : ℕ) < n then x.getD i false
    else if h2 : (i : ℕ) < n + M then w₁ ⟨i - n, by omega⟩
    else if h3 : (i : ℕ) < O then w₂ ⟨i - (n + M), by omega⟩
    else if h4 : (i : ℕ) < B then u ⟨i - O, by omega⟩
    else if (i : ℕ) = B then c₁
    else if (i : ℕ) = B + 1 then c₂
    else if (i : ℕ) = B + 3 then sel
    else if h5 : B + 7 ≤ (i : ℕ) ∧ (i : ℕ) < B + 7 + k then s ⟨i - (B + 7), by omega⟩
    else false

theorem readBit_hmBits_of_lt_n {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool)
    {c : ℕ} (hc : c < n) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s) c =
      x.getD c false := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp [hmBits, hc]

theorem readBit_hmBits_m1 {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool)
    {t : ℕ} (ht : t < k * p) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s) (n + t) =
      w₁ ⟨t, ht⟩ := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits, show ¬ (n + t < n) by omega, ↓reduceDIte, show n + t < n + k * p by omega,
    Nat.add_sub_cancel_left]

theorem readBit_hmBits_m2 {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool)
    {t : ℕ} (ht : t < k * p) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s) (n + k * p + t) =
      w₂ ⟨t, ht⟩ := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits, show ¬ (n + k * p + t < n) by omega,
    show ¬ (n + k * p + t < n + k * p) by omega,
    show n + k * p + t < n + 2 * (k * p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem readBit_hmBits_blockO {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool)
    {t : ℕ} (ht : t < W) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s)
      (n + 2 * (k * p) + t) = u ⟨t, ht⟩ := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits, show ¬ (n + 2 * (k * p) + t < n) by omega,
    show ¬ (n + 2 * (k * p) + t < n + k * p) by omega,
    show ¬ (n + 2 * (k * p) + t < n + 2 * (k * p)) by omega,
    show n + 2 * (k * p) + t < n + 2 * (k * p) + W by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem readBit_hmBits_coin {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s)
      (n + 2 * (k * p) + W) = c₁ := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits,
    show ¬ (n + 2 * (k * p) + W < n) by omega,
    show ¬ (n + 2 * (k * p) + W < n + k * p) by omega,
    show ¬ (n + 2 * (k * p) + W < n + 2 * (k * p)) by omega,
    show ¬ (n + 2 * (k * p) + W < n + 2 * (k * p) + W) by omega,
    ↓reduceDIte, ↓reduceIte]

theorem readBit_hmBits_coin2 {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s)
      (n + 2 * (k * p) + W + 1) = c₂ := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits,
    show ¬ (n + 2 * (k * p) + W + 1 < n) by omega,
    show ¬ (n + 2 * (k * p) + W + 1 < n + k * p) by omega,
    show ¬ (n + 2 * (k * p) + W + 1 < n + 2 * (k * p)) by omega,
    show ¬ (n + 2 * (k * p) + W + 1 < n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 1 = n + 2 * (k * p) + W) by omega,
    ↓reduceDIte, ↓reduceIte]

theorem readBit_hmBits_tmp {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s)
      (n + 2 * (k * p) + W + 2) = false := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits,
    show ¬ (n + 2 * (k * p) + W + 2 < n) by omega,
    show ¬ (n + 2 * (k * p) + W + 2 < n + k * p) by omega,
    show ¬ (n + 2 * (k * p) + W + 2 < n + 2 * (k * p)) by omega,
    show ¬ (n + 2 * (k * p) + W + 2 < n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 2 = n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 2 = n + 2 * (k * p) + W + 1) by omega,
    show ¬ (n + 2 * (k * p) + W + 2 = n + 2 * (k * p) + W + 3) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 ≤ n + 2 * (k * p) + W + 2 ∧
      n + 2 * (k * p) + W + 2 < n + 2 * (k * p) + W + 7 + k) by omega,
    ↓reduceDIte, ↓reduceIte]

theorem readBit_hmBits_sel {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s)
      (n + 2 * (k * p) + W + 3) = sel := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  simp only [hmBits,
    show ¬ (n + 2 * (k * p) + W + 3 < n) by omega,
    show ¬ (n + 2 * (k * p) + W + 3 < n + k * p) by omega,
    show ¬ (n + 2 * (k * p) + W + 3 < n + 2 * (k * p)) by omega,
    show ¬ (n + 2 * (k * p) + W + 3 < n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 3 = n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 3 = n + 2 * (k * p) + W + 1) by omega,
    ↓reduceDIte, ↓reduceIte]

theorem readBit_hmBits_q {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool)
    (j : Fin k) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s)
      (n + 2 * (k * p) + W + 7 + j) = s j := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  have hj := j.isLt
  have h5 : n + 2 * (k * p) + W + 7 ≤ n + 2 * (k * p) + W + 7 + (j : ℕ) ∧
      n + 2 * (k * p) + W + 7 + (j : ℕ) < n + 2 * (k * p) + W + 7 + k := by omega
  simp only [hmBits,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) < n) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) < n + k * p) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) < n + 2 * (k * p)) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) < n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) = n + 2 * (k * p) + W) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) = n + 2 * (k * p) + W + 1) by omega,
    show ¬ (n + 2 * (k * p) + W + 7 + (j : ℕ) = n + 2 * (k * p) + W + 3) by omega,
    h5, and_self, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left, Fin.eta]

theorem readBit_hmBits_of_ge_O_zero {n p k W : ℕ} (x : List Bool)
    (w₁ w₂ : Fin (k * p) → Bool) {q : ℕ} (hq : n + 2 * (k * p) ≤ q) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W)
      x (fun _ => false) w₁ w₂ false false false (fun _ => false)) q = false := by
  by_cases hqN : q < hmWidth n p k W
  · rw [readBit_of_lt _ hqN]
    dsimp only [hmBits]
    split_ifs <;> first | rfl | omega
  · rw [readBit_of_le _ (not_lt.mp hqN)]

theorem readBit_hmBits_eq_of_ne_coins {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ c₁' c₂' sel : Bool) (s : Fin k → Bool) {q : ℕ}
    (hq0 : q ≠ n + 2 * (k * p) + W) (hq1 : q ≠ n + 2 * (k * p) + W + 1) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s) q =
      readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁' c₂' sel s) q := by
  by_cases hqN : q < hmWidth n p k W
  · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN]
    dsimp only [hmBits]
    split_ifs <;> rfl
  · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]

theorem hmBits_eq_of_not_mem_q {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s₁ s₂ : Fin k → Bool)
    {i : Fin (hmWidth n p k W)}
    (hi : ¬ (n + 2 * (k * p) + W + 7 ≤ (i : ℕ) ∧ (i : ℕ) < n + 2 * (k * p) + W + 7 + k)) :
    hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s₁ i =
      hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s₂ i := by
  dsimp only [hmBits]
  simp only [hi, ↓reduceDIte]

theorem hmBits_eq_of_not_mem_blockO {n p k W : ℕ} (x : List Bool) (u₁ u₂ : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool)
    {i : Fin (hmWidth n p k W)}
    (hi : ¬ (n + 2 * (k * p) ≤ (i : ℕ) ∧ (i : ℕ) < n + 2 * (k * p) + W)) :
    hmBits (n := n) (p := p) (k := k) (W := W) x u₁ w₁ w₂ c₁ c₂ sel s i =
      hmBits (n := n) (p := p) (k := k) (W := W) x u₂ w₁ w₂ c₁ c₂ sel s i := by
  dsimp only [hmBits]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | exact absurd ⟨by omega, h4⟩ hi

theorem readBit_hmBits_ancilla_false {n p k W : ℕ} (x : List Bool) (u : Fin W → Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ sel : Bool) (s : Fin k → Bool) {q : ℕ}
    (hq : q = n + 2 * (k * p) + W + 4 ∨ q = n + 2 * (k * p) + W + 5 ∨
      q = n + 2 * (k * p) + W + 6 ∨
      (n + 2 * (k * p) + W + 7 + k ≤ q ∧ q ≤ n + 2 * (k * p) + W + 7 + 2 * k)) :
    readBit (hmBits (n := n) (p := p) (k := k) (W := W) x u w₁ w₂ c₁ c₂ sel s) q = false := by
  rw [readBit_of_lt _ (by have := hmWidth_ge n p k W; omega)]
  dsimp only [hmBits]
  split_ifs <;> first | rfl | omega

theorem classicalRun_hmBlockCSwapCodes {n p k W : ℕ} (x : List Bool)
    (w₁ w₂ : Fin (k * p) → Bool) (c₁ c₂ : Bool) (r : Fin k → Bool) :
    GateCode.classicalRun (hmBlockCSwapCodes n p k (n + 2 * (k * p) + W))
      (hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false) w₁ w₂ c₁ c₂ false r) =
      hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false)
        (if c₁ then w₁ else swapBlocks r w₁ w₂)
        (if c₁ then w₂ else swapBlocks r w₂ w₁)
        c₁ c₂ false r := by
  let M := k * p
  let O := n + 2 * M
  let B := O + W
  have hB_lt : B < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
  have hB2_lt : B + 2 < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
  let partialSwap (l : ℕ) (w₁ w₂ : Fin M → Bool) : Fin M → Bool :=
    BitString.blocksEquiv.symm fun j =>
      if (j : ℕ) < l ∧ !c₁ && r j then BitString.block w₂ j else BitString.block w₁ j
  have hprefix (l : ℕ) (hl : l ≤ k) :
      GateCode.classicalRun ((List.range l).flatMap (hmBlockCSwapStep n p k B))
        (hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false) w₁ w₂ c₁ c₂ false r) =
      hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false)
        (partialSwap l w₁ w₂) (partialSwap l w₂ w₁) c₁ c₂ false r := by
    induction l with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil]
      congr 1 <;>
      · apply (BitString.blocksEquiv (m := k) (k := p)).injective
        ext j t
        simp [partialSwap]
    | succ l ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append, ih (by omega)]
      set X0 := hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false)
        (partialSwap l w₁ w₂) (partialSwap l w₂ w₁) c₁ c₂ false r
      have hlp_le : l * p + p ≤ M := by
        calc l * p + p = (l + 1) * p := by ring
          _ ≤ k * p := Nat.mul_le_mul_right p hl
      let prep : List GateCode :=
        [(false, B, []), (false, B + 2, [B, B + 7 + l]), (false, B, [])]
      let loop : List GateCode :=
        (List.range p).flatMap fun t =>
          cswapWireCodes (B + 2) (n + l * p + t) (n + M + l * p + t)
      have hprep_bit (q : ℕ) :
          readBit (GateCode.classicalRun prep X0) q =
            if q = B + 2 then (!c₁ && r ⟨l, by omega⟩) else readBit X0 q := by
        have hX0_B : readBit X0 B = c₁ := readBit_hmBits_coin ..
        have hX0_B2 : readBit X0 (B + 2) = false := readBit_hmBits_tmp ..
        have hX0_ql : readBit X0 (B + 7 + l) = r ⟨l, by omega⟩ :=
          readBit_hmBits_q _ _ _ _ _ _ _ _ ⟨l, by omega⟩
        simp only [prep, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
          List.all_cons, List.all_nil, Bool.and_true, hB_lt, hB2_lt, and_true]
        by_cases hqB : q = B
        · subst hqB
          simp
        · by_cases hqB2 : q = B + 2
          · subst hqB2
            simp [show ¬ (B + 7 + l = B) by omega, hX0_B, hX0_B2, hX0_ql]
          · simp [hqB, hqB2]
      set X1 := GateCode.classicalRun prep X0
      have hX1_tmp : readBit X1 (B + 2) = (!c₁ && r ⟨l, by omega⟩) := by
        simpa [X1] using hprep_bit (B + 2)
      have hloop_bit (t₀ : ℕ) (ht₀ : t₀ ≤ p) (q : ℕ) :
          readBit (GateCode.classicalRun
            ((List.range t₀).flatMap fun t =>
              cswapWireCodes (B + 2) (n + l * p + t) (n + M + l * p + t)) X1) q =
          if n + l * p ≤ q ∧ q < n + l * p + t₀ then
            if !c₁ && r ⟨l, by omega⟩ then readBit X1 (q + M) else readBit X1 q
          else if n + M + l * p ≤ q ∧ q < n + M + l * p + t₀ then
            if !c₁ && r ⟨l, by omega⟩ then readBit X1 (q - M) else readBit X1 q
          else readBit X1 q := by
        induction t₀ generalizing q with
        | zero =>
          simp [show ¬ (n + l * p ≤ q ∧ q < n + l * p) by omega,
            show ¬ (n + M + l * p ≤ q ∧ q < n + M + l * p) by omega]
        | succ t₀ iht =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            GateCode.classicalRun_append]
          set Y := GateCode.classicalRun
            ((List.range t₀).flatMap fun t =>
              cswapWireCodes (B + 2) (n + l * p + t) (n + M + l * p + t)) X1
          have hlp : l * p + t₀ < M := by omega
          have ha_lt : n + l * p + t₀ < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
          have hb_lt : n + M + l * p + t₀ < hmWidth n p k W := by
            have := hmWidth_ge n p k W; omega
          have hY_tmp : readBit Y (B + 2) = (!c₁ && r ⟨l, by omega⟩) := by
            rw [iht (by omega) (B + 2),
              ite_eq_right (show ¬ (n + l * p ≤ B + 2 ∧ B + 2 < n + l * p + t₀) by omega),
              ite_eq_right (show ¬ (n + M + l * p ≤ B + 2 ∧ B + 2 < n + M + l * p + t₀) by omega),
              hX1_tmp]
          have hY_a : readBit Y (n + l * p + t₀) = readBit X1 (n + l * p + t₀) := by
            rw [iht (by omega) _,
              ite_eq_right (show ¬ (n + l * p ≤ n + l * p + t₀ ∧
                n + l * p + t₀ < n + l * p + t₀) by omega),
              ite_eq_right (show ¬ (n + M + l * p ≤ n + l * p + t₀ ∧
                n + l * p + t₀ < n + M + l * p + t₀) by omega)]
          have hY_b : readBit Y (n + M + l * p + t₀) = readBit X1 (n + M + l * p + t₀) := by
            rw [iht (by omega) _,
              ite_eq_right (show ¬ (n + l * p ≤ n + M + l * p + t₀ ∧
                n + M + l * p + t₀ < n + l * p + t₀) by omega),
              ite_eq_right (show ¬ (n + M + l * p ≤ n + M + l * p + t₀ ∧
                n + M + l * p + t₀ < n + M + l * p + t₀) by omega)]
          by_cases hqa : q = n + l * p + t₀
          · subst hqa
            rw [readBit_classicalRun_cswapWireCodes_a (by omega) (by omega) ha_lt hb_lt,
              hY_tmp, hY_a, hY_b,
              ite_eq_left (show n + l * p ≤ n + l * p + t₀ ∧
                n + l * p + t₀ < n + l * p + (t₀ + 1) by omega),
              show n + l * p + t₀ + M = n + M + l * p + t₀ by omega]
          · by_cases hqb : q = n + M + l * p + t₀
            · subst hqb
              rw [readBit_classicalRun_cswapWireCodes_b (by omega) (by omega) ha_lt hb_lt,
                hY_tmp, hY_a, hY_b,
                ite_eq_right (show ¬ (n + l * p ≤ n + M + l * p + t₀ ∧
                  n + M + l * p + t₀ < n + l * p + (t₀ + 1)) by omega),
                ite_eq_left (show n + M + l * p ≤ n + M + l * p + t₀ ∧
                  n + M + l * p + t₀ < n + M + l * p + (t₀ + 1) by omega),
                show n + M + l * p + t₀ - M = n + l * p + t₀ by omega]
            · rw [readBit_classicalRun_cswapWireCodes_of_ne hqa hqb, iht (by omega) q]
              have heq1 : (n + l * p ≤ q ∧ q < n + l * p + t₀) ↔
                  (n + l * p ≤ q ∧ q < n + l * p + (t₀ + 1)) := by omega
              have heq2 : (n + M + l * p ≤ q ∧ q < n + M + l * p + t₀) ↔
                  (n + M + l * p ≤ q ∧ q < n + M + l * p + (t₀ + 1)) := by omega
              simp only [heq1, heq2]
      set X2 := GateCode.classicalRun loop X1
      have hX2_bit (q : ℕ) :
          readBit X2 q =
            if n + l * p ≤ q ∧ q < n + l * p + p then
              if !c₁ && r ⟨l, by omega⟩ then readBit X1 (q + M) else readBit X1 q
            else if n + M + l * p ≤ q ∧ q < n + M + l * p + p then
              if !c₁ && r ⟨l, by omega⟩ then readBit X1 (q - M) else readBit X1 q
            else readBit X1 q := hloop_bit p le_rfl q
      have hX2_B : readBit X2 B = c₁ := by
        rw [hX2_bit B,
          ite_eq_right (show ¬ (n + l * p ≤ B ∧ B < n + l * p + p) by omega),
          ite_eq_right (show ¬ (n + M + l * p ≤ B ∧ B < n + M + l * p + p) by omega),
          hprep_bit B, ite_eq_right (show B ≠ B + 2 by omega)]
        exact readBit_hmBits_coin ..
      have hX2_B2 : readBit X2 (B + 2) = (!c₁ && r ⟨l, by omega⟩) := by
        rw [hX2_bit (B + 2),
          ite_eq_right (show ¬ (n + l * p ≤ B + 2 ∧ B + 2 < n + l * p + p) by omega),
          ite_eq_right (show ¬ (n + M + l * p ≤ B + 2 ∧ B + 2 < n + M + l * p + p) by omega),
          hX1_tmp]
      have hX2_ql : readBit X2 (B + 7 + l) = r ⟨l, by omega⟩ := by
        rw [hX2_bit (B + 7 + l),
          ite_eq_right (show ¬ (n + l * p ≤ B + 7 + l ∧ B + 7 + l < n + l * p + p) by omega),
          ite_eq_right (show ¬ (n + M + l * p ≤ B + 7 + l ∧
            B + 7 + l < n + M + l * p + p) by omega),
          hprep_bit (B + 7 + l), ite_eq_right (show B + 7 + l ≠ B + 2 by omega)]
        exact readBit_hmBits_q _ _ _ _ _ _ _ _ ⟨l, by omega⟩
      have hstep :
          GateCode.classicalRun (hmBlockCSwapStep n p k B l) X0 =
            GateCode.classicalRun prep X2 :=
        classicalRun_hmBlockCSwapStep n p k B l X0
      rw [hstep]
      refine funext_readBit fun q => ?_
      have hfin : readBit (GateCode.classicalRun prep X2) q =
          if q = B + 2 then false else readBit X2 q := by
        simp only [prep, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
          List.all_cons, List.all_nil, Bool.and_true, hB_lt, hB2_lt, and_true]
        by_cases hqB : q = B
        · subst hqB; simp
        · by_cases hqB2 : q = B + 2
          · subst hqB2
            simp [show ¬ (B + 7 + l = B) by omega, hX2_B, hX2_B2, hX2_ql]
          · simp [hqB, hqB2]
      rw [hfin]
      by_cases hqB2 : q = B + 2
      · subst hqB2
        rw [ite_eq_left rfl]
        exact (readBit_hmBits_tmp ..).symm
      · rw [ite_eq_right hqB2, hX2_bit q]
        by_cases h1 : n + l * p ≤ q ∧ q < n + l * p + p
        · rw [ite_eq_left h1]
          have hqM : q - n < M := by omega
          have hq_eq : q = n + (q - n) := by omega
          have hqM_eq : q + M = n + M + (q - n) := by omega
          rw [hprep_bit (q + M), ite_eq_right (show q + M ≠ B + 2 by omega),
            hprep_bit q, ite_eq_right (show q ≠ B + 2 by omega)]
          have hX0_qM : readBit X0 (q + M) = partialSwap l w₂ w₁ ⟨q - n, hqM⟩ := by
            rw [hqM_eq]
            exact readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM
          have hX0_q : readBit X0 q = partialSwap l w₁ w₂ ⟨q - n, hqM⟩ := by
            conv_lhs => rw [hq_eq]
            exact readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM
          rw [hX0_qM, hX0_q]
          conv_rhs => rw [hq_eq]
          rw [readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM]
          have hdiv : (q - n) / p = l := by
            have hlt1 : l * p ≤ q - n := by omega
            have hlt2 : q - n < (l + 1) * p := by linarith
            exact Nat.div_eq_of_lt_le hlt1 hlt2
          have hidx : (finProdFinEquiv.symm (⟨q - n, hqM⟩ : Fin (k * p))).1 = ⟨l, by omega⟩ := by
            ext; simpa [finProdFinEquiv_symm_apply] using hdiv
          simp only [partialSwap, BitString.blocksEquiv_symm_apply, hidx,
            show ¬ (l < l) by omega, show l < l + 1 by omega, false_and, true_and,
            ite_false]
          cases (!c₁ && r ⟨l, by omega⟩) <;> rfl
        · rw [ite_eq_right h1]
          by_cases h2 : n + M + l * p ≤ q ∧ q < n + M + l * p + p
          · rw [ite_eq_left h2]
            have hqM : q - (n + M) < M := by omega
            have hq_eq : q = n + M + (q - (n + M)) := by omega
            have hqM_eq : q - M = n + (q - (n + M)) := by omega
            rw [hprep_bit (q - M), ite_eq_right (show q - M ≠ B + 2 by omega),
              hprep_bit q, ite_eq_right (show q ≠ B + 2 by omega)]
            have hX0_qM : readBit X0 (q - M) = partialSwap l w₁ w₂ ⟨q - (n + M), hqM⟩ := by
              rw [hqM_eq]
              exact readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM
            have hX0_q : readBit X0 q = partialSwap l w₂ w₁ ⟨q - (n + M), hqM⟩ := by
              conv_lhs => rw [hq_eq]
              exact readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM
            rw [hX0_qM, hX0_q]
            conv_rhs => rw [hq_eq]
            rw [readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM]
            have hdiv : (q - (n + M)) / p = l := by
              have hlt1 : l * p ≤ q - (n + M) := by omega
              have hlt2 : q - (n + M) < (l + 1) * p := by linarith
              exact Nat.div_eq_of_lt_le hlt1 hlt2
            have hidx : (finProdFinEquiv.symm (⟨q - (n + M), hqM⟩ : Fin (k * p))).1 =
                ⟨l, by omega⟩ := by
              ext; simpa [finProdFinEquiv_symm_apply] using hdiv
            simp only [partialSwap, BitString.blocksEquiv_symm_apply, hidx,
              show ¬ (l < l) by omega, show l < l + 1 by omega, false_and, true_and,
              ite_false]
            cases (!c₁ && r ⟨l, by omega⟩) <;> rfl
          · rw [ite_eq_right h2, hprep_bit q, ite_eq_right hqB2]
            by_cases hqN : q < hmWidth n p k W
            · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN]
              dsimp only [X0, hmBits]
              split_ifs with ha hb hc hd
              · rfl
              · have hqM : q - n < M := by omega
                have hne_l : ((finProdFinEquiv.symm (⟨q - n, hqM⟩ : Fin (k * p))).1 : ℕ) ≠ l := by
                  intro hdiv
                  have hge : l * p ≤ q - n := by
                    have := Nat.div_mul_le_self (q - n) p
                    rw [show (q - n) / p = l from by
                      simpa [finProdFinEquiv_symm_apply] using hdiv] at this
                    exact this
                  have hlt2 : q - n < l * p + p := by
                    have h := Nat.lt_div_mul_add (a := q - n) (b := p) (by
                      by_contra hp0
                      have hpz : p = 0 := by omega
                      subst hpz; omega)
                    rw [show (q - n) / p = l from by
                      simpa [finProdFinEquiv_symm_apply] using hdiv] at h
                    linarith
                  exact h1 ⟨by omega, by omega⟩
                simp only [partialSwap, BitString.blocksEquiv_symm_apply]
                have hlt_iff : ((finProdFinEquiv.symm (⟨q - n, hqM⟩ : Fin (k * p))).1 : ℕ) < l ↔
                    ((finProdFinEquiv.symm (⟨q - n, hqM⟩ : Fin (k * p))).1 : ℕ) < l + 1 := by omega
                simp only [hlt_iff]
              · have hqM : q - (n + M) < M := by omega
                have hne_l :
                    ((finProdFinEquiv.symm (⟨q - (n + M), hqM⟩ : Fin (k * p))).1 : ℕ) ≠ l := by
                  intro hdiv
                  have hge : l * p ≤ q - (n + M) := by
                    have := Nat.div_mul_le_self (q - (n + M)) p
                    rw [show (q - (n + M)) / p = l from by
                      simpa [finProdFinEquiv_symm_apply] using hdiv] at this
                    exact this
                  have hlt2 : q - (n + M) < l * p + p := by
                    have h := Nat.lt_div_mul_add (a := q - (n + M)) (b := p) (by
                      by_contra hp0
                      have hpz : p = 0 := by omega
                      subst hpz; omega)
                    rw [show (q - (n + M)) / p = l from by
                      simpa [finProdFinEquiv_symm_apply] using hdiv] at h
                    linarith
                  exact h2 ⟨by omega, by omega⟩
                simp only [partialSwap, BitString.blocksEquiv_symm_apply]
                have hlt_iff :
                    ((finProdFinEquiv.symm (⟨q - (n + M), hqM⟩ : Fin (k * p))).1 : ℕ) < l ↔
                    ((finProdFinEquiv.symm (⟨q - (n + M), hqM⟩ : Fin (k * p))).1 : ℕ) < l + 1 := by
                  omega
                simp only [M, hlt_iff]
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
            · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  rw [classicalRun_hmBlockCSwapCodes_eq_flatMap, hprefix k le_rfl]
  congr 1
  · apply (BitString.blocksEquiv (m := k) (k := p)).injective
    ext j t
    cases c₁
    · simp [partialSwap, swapBlocks]
    · simp [partialSwap]
  · apply (BitString.blocksEquiv (m := k) (k := p)).injective
    ext j t
    cases c₁
    · simp [partialSwap, swapBlocks]
    · simp [partialSwap]

theorem classicalRun_hmRouteCodes {n p k W : ℕ} (hW : n + k * p ≤ W)
    (x : List Bool) (hx : x.length = n) (w₁ w₂ : Fin (k * p) → Bool)
    (c₁ c₂ : Bool) (s : Fin k → Bool) :
    GateCode.classicalRun
      (hmRouteCodes n (k * p) (n + 2 * (k * p)) (n + 2 * (k * p) + W))
      (hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false) w₁ w₂ c₁ c₂ false s) =
      hmBits (n := n) (p := p) (k := k) (W := W) x
        (glue (blockEmb n hW) (if c₁ && c₂ then w₂ else w₁) (inputState W x))
        (fun _ => false) (if c₁ && c₂ then w₁ else w₂) c₁ c₂ (c₁ && c₂) s := by
  let M := k * p
  let O := n + 2 * M
  let B := O + W
  set X0 := hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false) w₁ w₂ c₁ c₂ false s
  let copyList : List GateCode := (List.range n).map fun i => (false, O + i, [i])
  let selList : List GateCode := [(false, B + 3, [B, B + 1])]
  let cswapList : List GateCode :=
    (List.range M).flatMap fun t => cswapWireCodes (B + 3) (n + t) (n + M + t)
  let moveList : List GateCode :=
    (List.range M).flatMap fun t => GateCode.swapWireCodes (n + t) (O + n + t)
  have hcopy (l : ℕ) (hl : l ≤ n) (q : ℕ) :
      readBit (GateCode.classicalRun ((List.range l).map fun i => (false, O + i, [i])) X0) q =
        if O ≤ q ∧ q < O + l then x.getD (q - O) false else readBit X0 q := by
    induction l generalizing q with
    | zero => simp [show ¬ (O ≤ q ∧ q < O) by omega]
    | succ l ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, GateCode.classicalRun_append]
      set Y := GateCode.classicalRun ((List.range l).map fun i => (false, O + i, [i])) X0
      have hOl_lt : O + l < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
      have hYl : readBit Y l = x.getD l false := by
        rw [ih (by omega) l, ite_eq_right (show ¬ (O ≤ l ∧ l < O + l) by omega)]
        exact readBit_hmBits_of_lt_n _ _ _ _ _ _ _ _ (by omega)
      have hYOl : readBit Y (O + l) = false := by
        rw [ih (by omega) (O + l), ite_eq_right (show ¬ (O ≤ O + l ∧ O + l < O + l) by omega)]
        exact readBit_hmBits_blockO _ _ _ _ _ _ _ _ (t := l) (by omega)
      simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        List.all_cons, List.all_nil, Bool.and_true, hOl_lt, and_true, hYl]
      by_cases hq : q = O + l
      · subst hq
        rw [hYOl, ite_eq_left (show O ≤ O + l ∧ O + l < O + (l + 1) by omega)]
        simp
      · simp only [hq, decide_false, Bool.false_and, Bool.xor_false, ih (by omega) q]
        have hiff : (O ≤ q ∧ q < O + l) ↔ (O ≤ q ∧ q < O + (l + 1)) := by omega
        simp only [hiff]
  set X1 := GateCode.classicalRun copyList X0
  have hX1 (q : ℕ) :
      readBit X1 q = if O ≤ q ∧ q < O + n then x.getD (q - O) false else readBit X0 q :=
    hcopy n le_rfl q
  set X2 := GateCode.classicalRun selList X1
  have hX2 (q : ℕ) :
      readBit X2 q = if q = B + 3 then (c₁ && c₂) else readBit X1 q := by
    have hB3_lt : B + 3 < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
    have hX1_B : readBit X1 B = c₁ := by
      rw [hX1 B, ite_eq_right (show ¬ (O ≤ B ∧ B < O + n) by omega)]
      exact readBit_hmBits_coin ..
    have hX1_B1 : readBit X1 (B + 1) = c₂ := by
      rw [hX1 (B + 1), ite_eq_right (show ¬ (O ≤ B + 1 ∧ B + 1 < O + n) by omega)]
      exact readBit_hmBits_coin2 ..
    have hX1_B3 : readBit X1 (B + 3) = false := by
      rw [hX1 (B + 3), ite_eq_right (show ¬ (O ≤ B + 3 ∧ B + 3 < O + n) by omega)]
      exact readBit_hmBits_sel ..
    simp only [X2, selList, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hB3_lt, and_true, hX1_B, hX1_B1]
    by_cases hq : q = B + 3
    · subst hq; simp [hX1_B3]
    · simp [hq]
  have hcswap (l : ℕ) (hl : l ≤ M) (q : ℕ) :
      readBit (GateCode.classicalRun
        ((List.range l).flatMap fun t => cswapWireCodes (B + 3) (n + t) (n + M + t)) X2) q =
        if n ≤ q ∧ q < n + l then
          if c₁ && c₂ then readBit X2 (q + M) else readBit X2 q
        else if n + M ≤ q ∧ q < n + M + l then
          if c₁ && c₂ then readBit X2 (q - M) else readBit X2 q
        else readBit X2 q := by
    induction l generalizing q with
    | zero =>
      simp [show ¬ (n ≤ q ∧ q < n) by omega, show ¬ (n + M ≤ q ∧ q < n + M) by omega]
    | succ l ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      set Y := GateCode.classicalRun
        ((List.range l).flatMap fun t => cswapWireCodes (B + 3) (n + t) (n + M + t)) X2
      have ha_lt : n + l < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
      have hb_lt : n + M + l < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
      have hY_sel : readBit Y (B + 3) = (c₁ && c₂) := by
        rw [ih (by omega) (B + 3),
          ite_eq_right (show ¬ (n ≤ B + 3 ∧ B + 3 < n + l) by omega),
          ite_eq_right (show ¬ (n + M ≤ B + 3 ∧ B + 3 < n + M + l) by omega),
          hX2 (B + 3), ite_eq_left rfl]
      have hYa : readBit Y (n + l) = readBit X2 (n + l) := by
        rw [ih (by omega) _,
          ite_eq_right (show ¬ (n ≤ n + l ∧ n + l < n + l) by omega),
          ite_eq_right (show ¬ (n + M ≤ n + l ∧ n + l < n + M + l) by omega)]
      have hYb : readBit Y (n + M + l) = readBit X2 (n + M + l) := by
        rw [ih (by omega) _,
          ite_eq_right (show ¬ (n ≤ n + M + l ∧ n + M + l < n + l) by omega),
          ite_eq_right (show ¬ (n + M ≤ n + M + l ∧ n + M + l < n + M + l) by omega)]
      by_cases hqa : q = n + l
      · subst hqa
        rw [readBit_classicalRun_cswapWireCodes_a (by omega) (by omega) ha_lt hb_lt,
          hY_sel, hYa, hYb,
          ite_eq_left (show n ≤ n + l ∧ n + l < n + (l + 1) by omega),
          show n + l + M = n + M + l by omega]
      · by_cases hqb : q = n + M + l
        · subst hqb
          rw [readBit_classicalRun_cswapWireCodes_b (by omega) (by omega) ha_lt hb_lt,
            hY_sel, hYa, hYb,
            ite_eq_right (show ¬ (n ≤ n + M + l ∧ n + M + l < n + (l + 1)) by omega),
            ite_eq_left (show n + M ≤ n + M + l ∧ n + M + l < n + M + (l + 1) by omega),
            show n + M + l - M = n + l by omega]
        · rw [readBit_classicalRun_cswapWireCodes_of_ne hqa hqb, ih (by omega) q]
          have h1 : (n ≤ q ∧ q < n + l) ↔ (n ≤ q ∧ q < n + (l + 1)) := by omega
          have h2 : (n + M ≤ q ∧ q < n + M + l) ↔ (n + M ≤ q ∧ q < n + M + (l + 1)) := by omega
          simp only [h1, h2]
  set X3 := GateCode.classicalRun cswapList X2
  have hX3 (q : ℕ) :
      readBit X3 q =
        if n ≤ q ∧ q < n + M then
          if c₁ && c₂ then readBit X2 (q + M) else readBit X2 q
        else if n + M ≤ q ∧ q < n + M + M then
          if c₁ && c₂ then readBit X2 (q - M) else readBit X2 q
        else readBit X2 q := hcswap M le_rfl q
  have hmove (l : ℕ) (hl : l ≤ M) (q : ℕ) :
      readBit (GateCode.classicalRun
        ((List.range l).flatMap fun t => GateCode.swapWireCodes (n + t) (O + n + t)) X3) q =
        if n ≤ q ∧ q < n + l then readBit X3 (q + O)
        else if O + n ≤ q ∧ q < O + n + l then readBit X3 (q - O)
        else readBit X3 q := by
    induction l generalizing q with
    | zero =>
      simp [show ¬ (n ≤ q ∧ q < n) by omega, show ¬ (O + n ≤ q ∧ q < O + n) by omega]
    | succ l ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      set Y := GateCode.classicalRun
        ((List.range l).flatMap fun t => GateCode.swapWireCodes (n + t) (O + n + t)) X3
      have ha_lt : n + l < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
      have hb_lt : O + n + l < hmWidth n p k W := by have := hmWidth_ge n p k W; omega
      have hYa : readBit Y (n + l) = readBit X3 (n + l) := by
        rw [ih (by omega) _,
          ite_eq_right (show ¬ (n ≤ n + l ∧ n + l < n + l) by omega),
          ite_eq_right (show ¬ (O + n ≤ n + l ∧ n + l < O + n + l) by omega)]
      have hYb : readBit Y (O + n + l) = readBit X3 (O + n + l) := by
        rw [ih (by omega) _,
          ite_eq_right (show ¬ (n ≤ O + n + l ∧ O + n + l < n + l) by omega),
          ite_eq_right (show ¬ (O + n ≤ O + n + l ∧ O + n + l < O + n + l) by omega)]
      by_cases hqa : q = n + l
      · subst hqa
        rw [GateCode.readBit_classicalRun_swapWireCodes (by omega) ha_lt hb_lt,
          hYb, ite_eq_left (show n ≤ n + l ∧ n + l < n + (l + 1) by omega),
          show n + l + O = O + n + l by omega]
      · by_cases hqb : q = O + n + l
        · subst hqb
          rw [readBit_classicalRun_swapWireCodes_right (by omega) ha_lt hb_lt,
            hYa, ite_eq_right (show ¬ (n ≤ O + n + l ∧ O + n + l < n + (l + 1)) by omega),
            ite_eq_left (show O + n ≤ O + n + l ∧ O + n + l < O + n + (l + 1) by omega),
            show O + n + l - O = n + l by omega]
        · rw [GateCode.readBit_classicalRun_swapWireCodes_of_ne hqa hqb, ih (by omega) q]
          have h1 : (n ≤ q ∧ q < n + l) ↔ (n ≤ q ∧ q < n + (l + 1)) := by omega
          have h2 : (O + n ≤ q ∧ q < O + n + l) ↔ (O + n ≤ q ∧ q < O + n + (l + 1)) := by omega
          simp only [h1, h2]
  have hcomp :
      GateCode.classicalRun (hmRouteCodes n M O B) X0 =
        GateCode.classicalRun moveList X3 :=
    classicalRun_hmRouteCodes_split n M O B X0
  rw [hcomp]
  refine funext_readBit fun q => ?_
  rw [hmove M le_rfl q]
  by_cases hqN : q < hmWidth n p k W
  · by_cases hq_n : q < n
    · rw [ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
        ite_eq_right (show ¬ (O + n ≤ q ∧ q < O + n + M) by omega), hX3 q,
        ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
        ite_eq_right (show ¬ (n + M ≤ q ∧ q < n + M + M) by omega), hX2 q,
        ite_eq_right (show q ≠ B + 3 by omega), hX1 q,
        ite_eq_right (show ¬ (O ≤ q ∧ q < O + n) by omega),
        readBit_hmBits_of_lt_n _ _ _ _ _ _ _ _ hq_n,
        readBit_hmBits_of_lt_n _ _ _ _ _ _ _ _ hq_n]
    · by_cases hq_m1 : q < n + M
      · rw [ite_eq_left (show n ≤ q ∧ q < n + M by omega), hX3 (q + O),
          ite_eq_right (show ¬ (n ≤ q + O ∧ q + O < n + M) by omega),
          ite_eq_right (show ¬ (n + M ≤ q + O ∧ q + O < n + M + M) by omega),
          hX2 (q + O), ite_eq_right (show q + O ≠ B + 3 by omega),
          hX1 (q + O), ite_eq_right (show ¬ (O ≤ q + O ∧ q + O < O + n) by omega)]
        have hqO : q + O = O + (q - n + n) := by omega
        rw [hqO, readBit_hmBits_blockO (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _
          (t := q - n + n) (by omega)]
        have hq_eq : q = n + (q - n) := by omega
        conv_rhs => rw [hq_eq]
        rw [readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ (by omega)]
      · by_cases hq_m2 : q < O
        · rw [ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
            ite_eq_right (show ¬ (O + n ≤ q ∧ q < O + n + M) by omega), hX3 q,
            ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
            ite_eq_left (show n + M ≤ q ∧ q < n + M + M by omega),
            hX2 (q - M), ite_eq_right (show q - M ≠ B + 3 by omega),
            hX1 (q - M), ite_eq_right (show ¬ (O ≤ q - M ∧ q - M < O + n) by omega),
            hX2 q, ite_eq_right (show q ≠ B + 3 by omega),
            hX1 q, ite_eq_right (show ¬ (O ≤ q ∧ q < O + n) by omega)]
          have hqM : q - (n + M) < M := by omega
          have hq1 : q - M = n + (q - (n + M)) := by omega
          have hq2 : q = n + M + (q - (n + M)) := by omega
          have hX0_1 : readBit X0 (q - M) = w₁ ⟨q - (n + M), hqM⟩ := by
            rw [hq1]
            exact readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM
          have hX0_2 : readBit X0 q = w₂ ⟨q - (n + M), hqM⟩ := by
            conv_lhs => rw [hq2]
            exact readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM
          rw [hX0_1, hX0_2]
          conv_rhs => rw [hq2]
          rw [readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hqM]
          cases (c₁ && c₂) <;> rfl
        · by_cases hq_On : q < O + n
          · rw [ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
              ite_eq_right (show ¬ (O + n ≤ q ∧ q < O + n + M) by omega), hX3 q,
              ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
              ite_eq_right (show ¬ (n + M ≤ q ∧ q < n + M + M) by omega), hX2 q,
              ite_eq_right (show q ≠ B + 3 by omega), hX1 q,
              ite_eq_left (show O ≤ q ∧ q < O + n by omega)]
            have hq_eq : q = O + (q - O) := by omega
            conv_rhs => rw [hq_eq]
            rw [readBit_hmBits_blockO (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _
              (t := q - O) (by omega), glue_blockEmb_apply,
              dite_eq_right (show ¬ (n ≤ q - O ∧ q - O < n + M) by omega)]
            rfl
          · by_cases hq_OnM : q < O + n + M
            · rw [ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
                ite_eq_left (show O + n ≤ q ∧ q < O + n + M by omega), hX3 (q - O),
                ite_eq_left (show n ≤ q - O ∧ q - O < n + M by omega),
                hX2 (q - O + M), ite_eq_right (show q - O + M ≠ B + 3 by omega),
                hX1 (q - O + M), ite_eq_right (show ¬ (O ≤ q - O + M ∧ q - O + M < O + n) by omega),
                hX2 (q - O), ite_eq_right (show q - O ≠ B + 3 by omega),
                hX1 (q - O), ite_eq_right (show ¬ (O ≤ q - O ∧ q - O < O + n) by omega)]
              have ht : q - (O + n) < M := by omega
              have hq1 : q - O + M = n + M + (q - (O + n)) := by omega
              have hq2 : q - O = n + (q - (O + n)) := by omega
              have hq3 : q = O + (q - O) := by omega
              conv_lhs => rw [hq1, hq2]
              rw [readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ ht,
                readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ ht]
              conv_rhs => rw [hq3]
              rw [readBit_hmBits_blockO (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _
                (t := q - O) (by omega), glue_blockEmb_apply,
                dite_eq_left (show n ≤ q - O ∧ q - O < n + M by omega)]
              have hfin : (⟨q - O - n, by omega⟩ : Fin M) = ⟨q - (O + n), ht⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]
              cases (c₁ && c₂) <;> rfl
            · by_cases hq_B : q < B
              · rw [ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
                  ite_eq_right (show ¬ (O + n ≤ q ∧ q < O + n + M) by omega), hX3 q,
                  ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
                  ite_eq_right (show ¬ (n + M ≤ q ∧ q < n + M + M) by omega), hX2 q,
                  ite_eq_right (show q ≠ B + 3 by omega), hX1 q,
                  ite_eq_right (show ¬ (O ≤ q ∧ q < O + n) by omega)]
                have hq3 : q = O + (q - O) := by omega
                conv_lhs => rw [hq3]
                conv_rhs => rw [hq3]
                rw [readBit_hmBits_blockO (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _
                  (t := q - O) (by omega),
                  readBit_hmBits_blockO (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _
                  (t := q - O) (by omega), glue_blockEmb_apply,
                  dite_eq_right (show ¬ (n ≤ q - O ∧ q - O < n + M) by omega)]
                simp [inputState, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (show x.length ≤ q - O by omega)]
              · rw [ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
                  ite_eq_right (show ¬ (O + n ≤ q ∧ q < O + n + M) by omega), hX3 q,
                  ite_eq_right (show ¬ (n ≤ q ∧ q < n + M) by omega),
                  ite_eq_right (show ¬ (n + M ≤ q ∧ q < n + M + M) by omega), hX2 q]
                by_cases hqB3 : q = B + 3
                · subst hqB3
                  rw [ite_eq_left rfl]
                  exact (readBit_hmBits_sel ..).symm
                · rw [ite_eq_right hqB3, hX1 q,
                    ite_eq_right (show ¬ (O ≤ q ∧ q < O + n) by omega),
                    readBit_of_lt _ hqN, readBit_of_lt _ hqN]
                  dsimp only [X0, hmBits]
                  split_ifs <;> rfl
  · have hWge := hmWidth_ge n p k W
    rw [ite_eq_right (by omega),
      ite_eq_right (by omega),
      hX3 q, ite_eq_right (by omega),
      ite_eq_right (by omega),
      hX2 q, ite_eq_right (by omega),
      hX1 q, ite_eq_right (by omega),
      readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]

theorem classicalRun_hmFinalCodes_accepting {n p k W : ℕ} (hW0 : 0 < W)
    (Y : Fin (hmWidth n p k W) → Bool)
    (hclean : ∀ q, q = n + 2 * (k * p) + W + 4 ∨ q = n + 2 * (k * p) + W + 5 ∨
      q = n + 2 * (k * p) + W + 6 ∨
      (n + 2 * (k * p) + W + 7 + k ≤ q ∧ q ≤ n + 2 * (k * p) + W + 7 + 2 * k) →
      readBit Y q = false) :
    GateCode.classicalRun (hmFinalCodes k (n + 2 * (k * p)) (n + 2 * (k * p) + W)) Y ∈
      accepting (hmWidth n p k W) ↔
    if readBit Y (n + 2 * (k * p) + W) then
      readBit Y (n + 2 * (k * p)) = true
    else
      ∀ j : Fin k, readBit Y (n + 2 * (k * p) + W + 7 + j) = false := by
  let M := k * p
  let O := n + 2 * M
  let B := O + W
  have hWge := hmWidth_ge n p k W
  have hN0 : 0 < hmWidth n p k W := by omega
  rw [mem_accepting hN0,
    ← readBit_fin (GateCode.classicalRun (hmFinalCodes k O B) Y) ⟨0, hN0⟩]
  rw [show (⟨0, hN0⟩ : Fin (hmWidth n p k W)).val = 0 from rfl,
    classicalRun_hmFinalCodes_split,
    GateCode.readBit_classicalRun_swapCodes (by omega) (by omega)]
  set Y1 := GateCode.classicalRun [(false, B + 7 + k, [])] Y
  have hY1 (q : ℕ) : readBit Y1 q = if q = B + 7 + k then true else readBit Y q := by
    have hlt : B + 7 + k < hmWidth n p k W := by omega
    simp only [Y1, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_nil,
      hlt, and_true, Bool.and_true]
    by_cases hq : q = B + 7 + k
    · subst hq; simp [hclean (B + 7 + k) (by omega)]
    · simp [hq]
  have hloop (l : ℕ) (hl : l ≤ k) (q : ℕ) :
      readBit (GateCode.classicalRun
        ((List.range l).flatMap fun j =>
          [(false, B + 7 + j, []),
           (false, B + 7 + k + j + 1, [B + 7 + k + j, B + 7 + j]),
           (false, B + 7 + j, [])]) Y1) q =
        if h : B + 7 + k ≤ q ∧ q ≤ B + 7 + k + l then
          decide (∀ j : Fin (q - (B + 7 + k)), readBit Y (B + 7 + j) = false)
        else readBit Y q := by
    induction l generalizing q with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil, hY1]
      by_cases hq : q = B + 7 + k
      · subst hq
        rw [ite_eq_left rfl, dite_eq_left (by omega)]
        simp
      · rw [ite_eq_right hq, dite_eq_right (by omega)]
    | succ l ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      set Z := GateCode.classicalRun
        ((List.range l).flatMap fun j =>
          [(false, B + 7 + j, []),
           (false, B + 7 + k + j + 1, [B + 7 + k + j, B + 7 + j]),
           (false, B + 7 + j, [])]) Y1
      have hql_lt : B + 7 + l < hmWidth n p k W := by omega
      have haccl_lt : B + 7 + k + l + 1 < hmWidth n p k W := by omega
      have hZ_ql : readBit Z (B + 7 + l) = readBit Y (B + 7 + l) := by
        rw [ih (by omega) _, dite_eq_right (by omega)]
      have hZ_accl : readBit Z (B + 7 + k + l) =
          decide (∀ j : Fin l, readBit Y (B + 7 + j) = false) := by
        rw [ih (by omega) _, dite_eq_left (by omega)]
        have hsub : B + 7 + k + l - (B + 7 + k) = l := by omega
        rw [hsub]
      have hZ_accnext : readBit Z (B + 7 + k + l + 1) = false := by
        rw [ih (by omega) _, dite_eq_right (by omega), hclean _ (by omega)]
      simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        List.all_cons, List.all_nil, Bool.and_true, hql_lt, haccl_lt, and_true]
      by_cases hq1 : q = B + 7 + l
      · subst hq1
        simp only [decide_true, show ¬ (B + 7 + l = B + 7 + k + l + 1) by omega,
          decide_false, Bool.false_and, Bool.xor_false, Bool.xor_true, Bool.not_not, hZ_ql]
        rw [dite_eq_right (show ¬ (B + 7 + k ≤ B + 7 + l ∧
          B + 7 + l ≤ B + 7 + k + (l + 1)) by omega)]
      · by_cases hq2 : q = B + 7 + k + l + 1
        · subst hq2
          simp only [show ¬ (B + 7 + k + l + 1 = B + 7 + l) by omega,
            show ¬ (B + 7 + k + l = B + 7 + l) by omega,
            decide_true, decide_false, Bool.true_and, Bool.xor_false,
            Bool.xor_true, hZ_ql, hZ_accl, hZ_accnext, Bool.false_xor]
          rw [dite_eq_left (by omega)]
          have hsub : B + 7 + k + l + 1 - (B + 7 + k) = l + 1 := by omega
          rw [hsub, Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Fin.forall_fin_succ']
          rfl
        · simp only [hq1, hq2, decide_false, Bool.false_and, Bool.xor_false, ih (by omega) q]
          have hiff : (B + 7 + k ≤ q ∧ q ≤ B + 7 + k + l) ↔
              (B + 7 + k ≤ q ∧ q ≤ B + 7 + k + (l + 1)) := by omega
          by_cases h : B + 7 + k ≤ q ∧ q ≤ B + 7 + k + l
          · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
          · rw [dite_eq_right h, dite_eq_right (mt hiff.mpr h)]
  set Y2 := GateCode.classicalRun
    ((List.range k).flatMap fun j =>
      [(false, B + 7 + j, []),
       (false, B + 7 + k + j + 1, [B + 7 + k + j, B + 7 + j]),
       (false, B + 7 + j, [])]) Y1
  have hY2_B : readBit Y2 B = readBit Y B := by
    rw [hloop k le_rfl B, dite_eq_right (by omega)]
  have hY2_O : readBit Y2 O = readBit Y O := by
    rw [hloop k le_rfl O, dite_eq_right (by omega)]
  have hY2_b0 : readBit Y2 (B + 4) = false := by
    rw [hloop k le_rfl (B + 4), dite_eq_right (by omega), hclean _ (by omega)]
  have hY2_b1 : readBit Y2 (B + 5) = false := by
    rw [hloop k le_rfl (B + 5), dite_eq_right (by omega), hclean _ (by omega)]
  have hY2_ans : readBit Y2 (B + 6) = false := by
    rw [hloop k le_rfl (B + 6), dite_eq_right (by omega), hclean _ (by omega)]
  have hY2_acck : readBit Y2 (B + 7 + 2 * k) =
      decide (∀ j : Fin k, readBit Y (B + 7 + j) = false) := by
    rw [hloop k le_rfl (B + 7 + 2 * k), dite_eq_left (by omega)]
    have hsub : B + 7 + 2 * k - (B + 7 + k) = k := by omega
    rw [hsub]
  have hcore :
      GateCode.classicalRun (hmFinalCoreCodes k O B) Y =
        GateCode.classicalRun
          [(false, B, []),
           (false, B + 4, [B, B + 7 + 2 * k]),
           (false, B, []),
           (false, B + 5, [B, O]),
           (false, B + 6, [B + 4]),
           (false, B + 6, [B + 5])] Y2 :=
    classicalRun_hmFinalCoreCodes_split k O B Y
  rw [hcore]
  have hB_lt : B < hmWidth n p k W := by omega
  have hb0_lt : B + 4 < hmWidth n p k W := by omega
  have hb1_lt : B + 5 < hmWidth n p k W := by omega
  have hans_lt : B + 6 < hmWidth n p k W := by omega
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hB_lt, hb0_lt, hb1_lt, hans_lt, and_true,
    show ¬ (B + 6 = B + 5) by omega, show ¬ (B + 6 = B + 4) by omega,
    show ¬ (B + 6 = B) by omega, show ¬ (B + 5 = B + 4) by omega,
    show ¬ (B + 5 = B) by omega, show ¬ (B + 4 = B) by omega,
    show ¬ (B + 7 + 2 * k = B) by omega, show ¬ (O = B + 4) by omega, show ¬ (O = B) by omega,
    decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.xor_true,
    hY2_B, hY2_O, hY2_b0, hY2_b1, hY2_ans, hY2_acck, Bool.false_xor]
  cases readBit Y B <;> simp [B, O, M]

end Papers.arxiv_2607_21477

end
