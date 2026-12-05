module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.NormalFormScheme
import Mathlib.Data.Fintype.BigOperators

/-!
# Slot-Swap and Hybrid Gadgets for Normal-Form Plaintext Expansion

This module provides the wire-routing, inactive-slot replacement, hybrid oracle, and
single-slot splitter/joiner gadgets used to prove the `ℓ`-step pseudorandomness hybrid of
**Corollary 3.8** (`cor:pseudorandom`, `main.tex` L610–658) in `NormalFormExpansion.lean`.

## Main definitions

* `swapInactSlotEquiv`: involutive wire bijection swapping a leading `ctW`-qubit register with the
  inactive `ctW`-qubit half of slot `k : Fin ℓ`.
* `nfHybSlotProg`, `nfHybSlotPlaceholderProg`, `nfHybEncOracle`: hybrid `r` label wrappers and
  encryption oracles interpolating between Construction 1 (`r = 0`) and Construction 2 (`r = ℓ`).
* `nfEncSplitProg`, `nfChalSplitProg`, `nfEncJoinProg`: splitter/joiner programs wiring a single
  inactive slot into `SlotHybridCompiler.slotHybridAdv`.
* `nfUpdateInactKey`: inactive-key update helper for averaging over the target slot key.

## Main results

* `eval_swapInactSlot_discard`: replacing one inactive slot half in a `foldTensorStates` product.
* `nfHybEncOracle_zero_eq`, `nfHybEncOracle_full_eq`: hybrid endpoints match Construction 1 and
  Construction 2.
* `eval_nfEncJoinProg_joinState`: single-slot joiner reproduces `nfHybEncOracle ... k` on a real
  encryption of `0` and `nfHybEncOracle ... (k + 1)` on `maxMixedQubits`.
* `nfSum_updateInactKey`: key-distribution invariance under resampling one inactive slot key.

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 3 (Corollary 3.8, `cor:pseudorandom`).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Slot-Swap and Wire-Routing Gadgets -/

private theorem packBlocksEquiv_symm_apply {k w : ℕ} (x : Fin (k * w) → Bool)
    (i : Fin k) (j : Fin w) :
    (packBlocksEquiv k w).symm x i j =
      x ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ := by
  have h := packBlocksEquiv_apply_block ((packBlocksEquiv k w).symm x) i j
  rw [(packBlocksEquiv k w).apply_symm_apply] at h
  exact h.symm

/-- Involutive wire bijection swapping the leading `ctW`-qubit register with either the left
(`inactRight = false`) or right (`inactRight = true`) `ctW`-qubit half of block `k : Fin ℓ` inside
`ℓ * (ctW + ctW)` qubits. -/
def swapInactSlotEquiv (ℓ ctW : ℕ) (k : Fin ℓ) (inactRight : Bool) :
    Fin (ctW + ℓ * (ctW + ctW)) ≃ Fin (ctW + ℓ * (ctW + ctW)) :=
  let start := ctW + k.val * (ctW + ctW) + if inactRight then ctW else 0
  have hbound : start + ctW ≤ ctW + ℓ * (ctW + ctW) := by
    have hk : k.val + 1 ≤ ℓ := k.isLt
    have hmul : (k.val + 1) * (ctW + ctW) ≤ ℓ * (ctW + ctW) := Nat.mul_le_mul_right _ hk
    dsimp only [start]
    split_ifs <;> nlinarith
  have hstart_ge : ctW ≤ start := by dsimp only [start]; omega
  let f (x : Fin (ctW + ℓ * (ctW + ctW))) : Fin (ctW + ℓ * (ctW + ctW)) :=
    if hx1 : x.val < ctW then
      ⟨start + x.val, by omega⟩
    else if hx2 : start ≤ x.val ∧ x.val < start + ctW then
      ⟨x.val - start, by omega⟩
    else x
  have hinv : ∀ x, f (f x) = x := fun x => by
    have hsg := hstart_ge
    have hbd := hbound
    by_cases hx1 : x.val < ctW
    · have hf1 : f x = ⟨start + x.val, by omega⟩ := by dsimp only [f]; simp [hx1]
      rw [hf1]; dsimp only [f]
      have h1 : ¬(start + x.val < ctW) := by omega
      have h2 : start ≤ start + x.val ∧ start + x.val < start + ctW := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact Fin.ext (by simp)
    · by_cases hx2 : start ≤ x.val ∧ x.val < start + ctW
      · have hf1 : f x = ⟨x.val - start, by omega⟩ := by dsimp only [f]; simp [hx1, hx2]
        rw [hf1]; dsimp only [f]
        have h1 : x.val - start < ctW := by omega
        simp only [h1, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
      · have hf1 : f x = x := by dsimp only [f]; simp [hx1, hx2]
        rw [hf1, hf1]
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }

private theorem swapInactSlotEquiv_symm_apply {ℓ ctW : ℕ} (k : Fin ℓ) (inactRight : Bool)
    (x : Fin (ctW + ℓ * (ctW + ctW))) :
    (swapInactSlotEquiv ℓ ctW k inactRight).symm x =
      let start := ctW + k.val * (ctW + ctW) + if inactRight then ctW else 0
      if hx : x.val < ctW then
        ⟨start + x.val, by
          have hk : k.val + 1 ≤ ℓ := k.isLt
          have hmul : (k.val + 1) * (ctW + ctW) ≤ ℓ * (ctW + ctW) := Nat.mul_le_mul_right _ hk
          dsimp only [start]; split_ifs <;> nlinarith⟩
      else if start ≤ x.val ∧ x.val < start + ctW then
        ⟨x.val - start, by
          have _h1 : ctW ≤ start := by dsimp only [start]; omega
          have _h2 : start + ctW ≤ ctW + ℓ * (ctW + ctW) := by
            have hk : k.val + 1 ≤ ℓ := k.isLt
            have hmul : (k.val + 1) * (ctW + ctW) ≤ ℓ * (ctW + ctW) := Nat.mul_le_mul_right _ hk
            dsimp only [start]; split_ifs <;> nlinarith
          omega⟩
      else x := by
  dsimp only [swapInactSlotEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

/-- Swapping `σ : QubitState ctW` into the inactive half of slot `k` of a `foldTensorStates`
product and discarding the displaced `ctW`-qubit register replaces slot `k`'s inactive half with
`σ` while preserving all other halves. -/
theorem eval_swapInactSlot_discard {ℓ ctW : ℕ} (k : Fin ℓ) (inactRight : Bool)
    (σ : QubitState ctW) (τ₀ τ₁ : Fin ℓ → QubitState ctW) :
    ((QProg.reindex (swapInactSlotEquiv ℓ ctW k inactRight)).comp
      (((QProg.discard ctW).onLeft (ℓ * (ctW + ctW))).comp
        (QProg.reindex (finCongr (Nat.zero_add (ℓ * (ctW + ctW))))))).eval.applyState
        (joinState σ (foldTensorStates ℓ fun i => joinState (τ₀ i) (τ₁ i))) =
      foldTensorStates ℓ fun i =>
        if i = k then
          if inactRight then joinState (τ₀ i) σ else joinState σ (τ₁ i)
        else joinState (τ₀ i) (τ₁ i) := by
  have hswap : (QProg.reindex (swapInactSlotEquiv ℓ ctW k inactRight)).eval.applyState
        (joinState σ (foldTensorStates ℓ fun i => joinState (τ₀ i) (τ₁ i))) =
      joinState (if inactRight then τ₁ k else τ₀ k)
        (foldTensorStates ℓ fun i =>
          if i = k then
            if inactRight then joinState (τ₀ i) σ else joinState σ (τ₁ i)
          else joinState (τ₀ i) (τ₁ i)) := by
    apply DensityState.ext; ext u v
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, foldTensorStates_mat]
    have hcoord : ∀ z : Fin (ctW + ℓ * (ctW + ctW)) → Bool,
        let w := (bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm z
        (splitBitsEquiv ctW (ℓ * (ctW + ctW)) w).1 =
          (if inactRight then
            (splitBitsEquiv ctW ctW
              ((packBlocksEquiv ℓ (ctW + ctW)).symm
                (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2 k)).2
           else
            (splitBitsEquiv ctW ctW
              ((packBlocksEquiv ℓ (ctW + ctW)).symm
                (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2 k)).1) ∧
        (∀ i : Fin ℓ, i ≠ k →
          (packBlocksEquiv ℓ (ctW + ctW)).symm (splitBitsEquiv ctW (ℓ * (ctW + ctW)) w).2 i =
            (packBlocksEquiv ℓ (ctW + ctW)).symm (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2 i) ∧
        (if inactRight then
          (splitBitsEquiv ctW ctW
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW)) w).2 k)).1 =
            (splitBitsEquiv ctW ctW
              ((packBlocksEquiv ℓ (ctW + ctW)).symm
                (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2 k)).1 ∧
          (splitBitsEquiv ctW ctW
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW)) w).2 k)).2 =
            (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).1
         else
          (splitBitsEquiv ctW ctW
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW)) w).2 k)).1 =
            (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).1 ∧
          (splitBitsEquiv ctW ctW
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW)) w).2 k)).2 =
            (splitBitsEquiv ctW ctW
              ((packBlocksEquiv ℓ (ctW + ctW)).symm
                (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2 k)).2) := by
      intro z
      let start := ctW + k.val * (ctW + ctW) + if inactRight then ctW else 0
      refine ⟨?_, ?_, ?_⟩
      · cases inactRight
        · simp only [Bool.false_eq_true, ↓reduceIte]
          ext j
          simp only [splitBitsEquiv_fst,
            splitBitsEquiv_snd, bitEquiv_symm_apply, packBlocksEquiv_symm_apply]
          have hval : (swapInactSlotEquiv ℓ ctW k false).symm (Fin.castAdd (ℓ * (ctW + ctW)) j) =
              ⟨ctW + (k.val * (ctW + ctW) + j.val), by
                have hk : k.val + 1 ≤ ℓ := k.isLt; have hj := j.isLt
                have := Nat.mul_le_mul_right (ctW + ctW) hk; nlinarith⟩ := by
            rw [swapInactSlotEquiv_symm_apply]
            simp only [Fin.val_castAdd, j.isLt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            exact Fin.ext (by simp; omega)
          have hsym : (swapInactSlotEquiv ℓ ctW k false) (Fin.castAdd (ℓ * (ctW + ctW)) j) =
              (swapInactSlotEquiv ℓ ctW k false).symm (Fin.castAdd (ℓ * (ctW + ctW)) j) := rfl
          rw [hsym, hval]
          exact congrArg z (Fin.ext (by simp))
        · simp only [↓reduceIte]
          ext j
          simp only [splitBitsEquiv_fst,
            splitBitsEquiv_snd, bitEquiv_symm_apply, packBlocksEquiv_symm_apply]
          have hval : (swapInactSlotEquiv ℓ ctW k true).symm (Fin.castAdd (ℓ * (ctW + ctW)) j) =
              ⟨ctW + (k.val * (ctW + ctW) + (ctW + j.val)), by
                have hk : k.val + 1 ≤ ℓ := k.isLt; have hj := j.isLt
                have := Nat.mul_le_mul_right (ctW + ctW) hk; nlinarith⟩ := by
            rw [swapInactSlotEquiv_symm_apply]
            simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, ↓reduceIte]
            exact Fin.ext (by simp; omega)
          have hsym : (swapInactSlotEquiv ℓ ctW k true) (Fin.castAdd (ℓ * (ctW + ctW)) j) =
              (swapInactSlotEquiv ℓ ctW k true).symm (Fin.castAdd (ℓ * (ctW + ctW)) j) := rfl
          rw [hsym, hval]
          exact congrArg z (Fin.ext (by simp; omega))
      · intro i hik
        ext j
        simp only [splitBitsEquiv_snd, packBlocksEquiv_symm_apply,
          bitEquiv_symm_apply]
        have hval : (swapInactSlotEquiv ℓ ctW k inactRight)
            (Fin.natAdd ctW ⟨i.val * (ctW + ctW) + j.val, by
              have := i.isLt; have := j.isLt; nlinarith⟩) =
            Fin.natAdd ctW ⟨i.val * (ctW + ctW) + j.val, by
              have := i.isLt; have := j.isLt; nlinarith⟩ := by
          change (swapInactSlotEquiv ℓ ctW k inactRight).symm _ = _
          rw [swapInactSlotEquiv_symm_apply]
          have h1 : ¬(ctW + (i.val * (ctW + ctW) + j.val) < ctW) := by omega
          have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          have h2 : ¬(start ≤ ctW + (i.val * (ctW + ctW) + j.val) ∧
              ctW + (i.val * (ctW + ctW) + j.val) < start + ctW) := by
            dsimp only [start]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hm : (i.val + 1) * (ctW + ctW) ≤ k.val * (ctW + ctW) :=
                Nat.mul_le_mul_right _ hlt
              have hm' : i.val * (ctW + ctW) + (ctW + ctW) ≤ k.val * (ctW + ctW) := by
                linarith [hm]
              have hj : j.val < ctW + ctW := j.isLt
              cases inactRight <;> simp <;> omega
            · have hm : (k.val + 1) * (ctW + ctW) ≤ i.val * (ctW + ctW) :=
                Nat.mul_le_mul_right _ hgt
              have hm' : k.val * (ctW + ctW) + (ctW + ctW) ≤ i.val * (ctW + ctW) := by
                linarith [hm]
              cases inactRight <;> simp <;> omega
          simp only [Fin.val_natAdd, h1, ↓reduceDIte]
          change (if start ≤ ctW + (i.val * (ctW + ctW) + j.val) ∧
              ctW + (i.val * (ctW + ctW) + j.val) < start + ctW then _ else _) = _
          simp only [h2, ↓reduceIte]
        rw [hval]
      · cases inactRight
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨funext fun j => ?_, funext fun j => ?_⟩
          · simp only [splitBitsEquiv_fst,
              splitBitsEquiv_snd, packBlocksEquiv_symm_apply, bitEquiv_symm_apply]
            have hval : (swapInactSlotEquiv ℓ ctW k false)
                (Fin.natAdd ctW ⟨k.val * (ctW + ctW) + (Fin.castAdd ctW j).val, by
                  simp only [Fin.val_castAdd]; have := k.isLt; have := j.isLt; nlinarith⟩) =
                Fin.castAdd (ℓ * (ctW + ctW)) j := by
              change (swapInactSlotEquiv ℓ ctW k false).symm _ = _
              rw [swapInactSlotEquiv_symm_apply]
              have h1 : ¬(ctW + (k.val * (ctW + ctW) + j.val) < ctW) := by omega
              have h2 : ctW + k.val * (ctW + ctW) + 0 ≤ ctW + (k.val * (ctW + ctW) + j.val) ∧
                  ctW + (k.val * (ctW + ctW) + j.val) < ctW + k.val * (ctW + ctW) + 0 + ctW := by
                have := j.isLt; omega
              simp only [Fin.val_natAdd, Fin.val_castAdd, Bool.false_eq_true, ↓reduceDIte,
                ↓reduceIte, h1, h2]
              exact Fin.ext (by simp; omega)
            rw [hval]
          · simp only [splitBitsEquiv_snd,
              packBlocksEquiv_symm_apply, bitEquiv_symm_apply]
            have hval : (swapInactSlotEquiv ℓ ctW k false)
                (Fin.natAdd ctW ⟨k.val * (ctW + ctW) + (Fin.natAdd ctW j).val, by
                  simp only [Fin.val_natAdd]; have := k.isLt; have := j.isLt; nlinarith⟩) =
                Fin.natAdd ctW ⟨k.val * (ctW + ctW) + (Fin.natAdd ctW j).val, by
                  simp only [Fin.val_natAdd]; have := k.isLt; have := j.isLt; nlinarith⟩ := by
              change (swapInactSlotEquiv ℓ ctW k false).symm _ = _
              rw [swapInactSlotEquiv_symm_apply]
              have h1 : ¬(ctW + (k.val * (ctW + ctW) + (ctW + j.val)) < ctW) := by omega
              have h2 : ¬(ctW + k.val * (ctW + ctW) + 0 ≤
                  ctW + (k.val * (ctW + ctW) + (ctW + j.val)) ∧
                  ctW + (k.val * (ctW + ctW) + (ctW + j.val)) <
                  ctW + k.val * (ctW + ctW) + 0 + ctW) := by omega
              simp only [Fin.val_natAdd, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, h1, h2]
            rw [hval]
        · simp only [↓reduceIte]
          refine ⟨funext fun j => ?_, funext fun j => ?_⟩
          · simp only [splitBitsEquiv_fst,
              splitBitsEquiv_snd, packBlocksEquiv_symm_apply, bitEquiv_symm_apply]
            have hval : (swapInactSlotEquiv ℓ ctW k true)
                (Fin.natAdd ctW ⟨k.val * (ctW + ctW) + (Fin.castAdd ctW j).val, by
                  simp only [Fin.val_castAdd]; have := k.isLt; have := j.isLt; nlinarith⟩) =
                Fin.natAdd ctW ⟨k.val * (ctW + ctW) + (Fin.castAdd ctW j).val, by
                  simp only [Fin.val_castAdd]; have := k.isLt; have := j.isLt; nlinarith⟩ := by
              change (swapInactSlotEquiv ℓ ctW k true).symm _ = _
              rw [swapInactSlotEquiv_symm_apply]
              have h1 : ¬(ctW + (k.val * (ctW + ctW) + j.val) < ctW) := by omega
              have h2 : ¬(ctW + k.val * (ctW + ctW) + ctW ≤
                  ctW + (k.val * (ctW + ctW) + j.val) ∧
                  ctW + (k.val * (ctW + ctW) + j.val) <
                  ctW + k.val * (ctW + ctW) + ctW + ctW) := by have := j.isLt; omega
              simp only [Fin.val_natAdd, Fin.val_castAdd, ↓reduceDIte, ↓reduceIte, h1, h2]
            rw [hval]
          · simp only [splitBitsEquiv_fst,
              splitBitsEquiv_snd, packBlocksEquiv_symm_apply, bitEquiv_symm_apply]
            have hval : (swapInactSlotEquiv ℓ ctW k true)
                (Fin.natAdd ctW ⟨k.val * (ctW + ctW) + (Fin.natAdd ctW j).val, by
                  simp only [Fin.val_natAdd]; have := k.isLt; have := j.isLt; nlinarith⟩) =
                Fin.castAdd (ℓ * (ctW + ctW)) j := by
              change (swapInactSlotEquiv ℓ ctW k true).symm _ = _
              rw [swapInactSlotEquiv_symm_apply]
              have h1 : ¬(ctW + (k.val * (ctW + ctW) + (ctW + j.val)) < ctW) := by omega
              have h2 : ctW + k.val * (ctW + ctW) + ctW ≤
                  ctW + (k.val * (ctW + ctW) + (ctW + j.val)) ∧
                  ctW + (k.val * (ctW + ctW) + (ctW + j.val)) <
                  ctW + k.val * (ctW + ctW) + ctW + ctW := by have := j.isLt; omega
              simp only [Fin.val_natAdd, ↓reduceDIte, ↓reduceIte, h1, h2]
              exact Fin.ext (by simp; omega)
            rw [hval]
    rcases hcoord u with ⟨huL, huNe, huK⟩
    rcases hcoord v with ⟨hvL, hvNe, hvK⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have hrest :
        (∏ i ∈ Finset.univ.erase k,
          (joinState (τ₀ i) (τ₁ i)).mat
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              ((splitBitsEquiv ctW (ℓ * (ctW + ctW))
                ((bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm u)).2) i)
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              ((splitBitsEquiv ctW (ℓ * (ctW + ctW))
                ((bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm v)).2) i)) =
        (∏ i ∈ Finset.univ.erase k,
          (if i = k then
              if inactRight then joinState (τ₀ i) σ else joinState σ (τ₁ i)
            else joinState (τ₀ i) (τ₁ i)).mat
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              ((splitBitsEquiv ctW (ℓ * (ctW + ctW)) u).2) i)
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              ((splitBitsEquiv ctW (ℓ * (ctW + ctW)) v).2) i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      rw [huNe i hik, hvNe i hik]
      simp only [hik, ↓reduceIte]
    have hleft_prod :
        σ.mat (splitBitsEquiv ctW (ℓ * (ctW + ctW))
            ((bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm u)).1
          (splitBitsEquiv ctW (ℓ * (ctW + ctW))
            ((bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm v)).1 *
          ((joinState (τ₀ k) (τ₁ k)).mat
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW))
                ((bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm u)).2 k)
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW))
                ((bitEquiv (swapInactSlotEquiv ℓ ctW k inactRight)).symm v)).2 k)) =
        (if inactRight then τ₁ k else τ₀ k).mat
          (splitBitsEquiv ctW (ℓ * (ctW + ctW)) u).1
          (splitBitsEquiv ctW (ℓ * (ctW + ctW)) v).1 *
          ((if inactRight then joinState (τ₀ k) σ else joinState σ (τ₁ k)).mat
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW)) u).2 k)
            ((packBlocksEquiv ℓ (ctW + ctW)).symm
              (splitBitsEquiv ctW (ℓ * (ctW + ctW)) v).2 k)) := by
      rw [huL, hvL]
      cases inactRight
      · simp only [Bool.false_eq_true, ↓reduceIte, joinState_mat, submatrix_apply,
          kroneckerMap_apply] at huK hvK ⊢
        rw [huK.1, huK.2, hvK.1, hvK.2]; ring
      · simp only [↓reduceIte, joinState_mat, submatrix_apply, kroneckerMap_apply] at huK hvK ⊢
        rw [huK.1, huK.2, hvK.1, hvK.2]; ring
    have hpack : ∀ (z : Fin (ctW + ℓ * (ctW + ctW)) → Bool) (i : Fin ℓ),
        (fun j : Fin (ctW + ctW) =>
          (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2
            ⟨i.val * (ctW + ctW) + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) =
        (packBlocksEquiv ℓ (ctW + ctW)).symm (splitBitsEquiv ctW (ℓ * (ctW + ctW)) z).2 i :=
      fun z i => funext fun j => (packBlocksEquiv_symm_apply _ i j).symm
    simp only [↓reduceIte, hpack]
    simp only [joinState_mat, submatrix_apply, kroneckerMap_apply] at hleft_prod hrest
    rw [← mul_assoc, hleft_prod, hrest, mul_assoc]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, hswap, QProg.eval_comp,
    CPTPChannel.comp_applyState, QProg.eval_onLeft_joinState, QProg.eval_discard_applyState]
  apply DensityState.ext; ext a b
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
    submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
  have h1 : ∀ z : Fin (ℓ * (ctW + ctW)) → Bool,
      (splitBitsEquiv 0 (ℓ * (ctW + ctW))
        ((bitEquiv (finCongr (Nat.zero_add (ℓ * (ctW + ctW))))).symm z)).1 = fun _ => false :=
    fun _ => Subsingleton.elim _ _
  have h2 : ∀ z : Fin (ℓ * (ctW + ctW)) → Bool,
      (splitBitsEquiv 0 (ℓ * (ctW + ctW))
        ((bitEquiv (finCongr (Nat.zero_add (ℓ * (ctW + ctW))))).symm z)).2 = z :=
    fun z => funext fun i => by
      simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
      exact congrArg z (Fin.ext (by simp))
  rw [h1 a, h1 b, h2 a, h2 b]; simp

/-- Wire bijection routing `(ctW, (prefW, w)) ↦ (prefW, (ctW, w))`. -/
def liftPrefPastLeftEquiv (ctW prefW w : ℕ) :
    Fin (ctW + (prefW + w)) ≃ Fin (prefW + (ctW + w)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let e2 : Fin ctW ⊕ (Fin prefW ⊕ Fin w) ≃ Fin prefW ⊕ (Fin ctW ⊕ Fin w) :=
    { toFun
        | Sum.inl c => Sum.inr (Sum.inl c)
        | Sum.inr (Sum.inl p) => Sum.inl p
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      invFun
        | Sum.inl p => Sum.inr (Sum.inl p)
        | Sum.inr (Sum.inl c) => Sum.inl c
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      left_inv := fun z => by rcases z with c | (p | x) <;> rfl
      right_inv := fun z => by rcases z with p | (c | x) <;> rfl }
  let e3 := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Channel prepending a fixed state `σ : QubitState ctW` on the left of a `w`-qubit state. -/
private noncomputable def prependStateChannel {ctW w : ℕ} (σ : QubitState ctW) :
    CPTPChannel (Fin w → Bool) (Fin (ctW + w) → Bool) :=
  (CPTPChannel.reindex (splitBitsEquiv ctW w).symm).comp
    ((CPTPChannel.reindex (Equiv.prodComm (Fin w → Bool) (Fin ctW → Bool))).comp
      (CPTPChannel.appendAncilla σ))

private theorem prependStateChannel_applyState {ctW w : ℕ}
    (σ : QubitState ctW) (ρ : QubitState w) :
    (prependStateChannel σ).applyState ρ = joinState σ ρ := by
  apply DensityState.ext; ext p q
  simp only [prependStateChannel, CPTPChannel.comp_applyState, CPTPChannel.reindex_applyState,
    CPTPChannel.appendAncilla_applyState, reindexState_mat, submatrix_apply, tensorState_mat,
    joinState_mat, kroneckerMap_apply, Equiv.symm_symm, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Local transparent copy of `wireOnRight` (`(I_pref ⊗ Φ)` acting on `pref + a → pref + b`). -/
private noncomputable def rightWire (pref : ℕ) {a b : ℕ}
    (Φ : CPTPChannel (Fin a → Bool) (Fin b → Bool)) :
    CPTPChannel (Fin (pref + a) → Bool) (Fin (pref + b) → Bool) :=
  (CPTPChannel.reindex (splitBitsEquiv pref b).symm).comp
    ((CPTPChannel.onRight (Fin pref → Bool) Φ).comp
      (CPTPChannel.reindex (splitBitsEquiv pref a)))

private theorem rightWire_comp (pref : ℕ) {a b c : ℕ}
    (Ψ : CPTPChannel (Fin b → Bool) (Fin c → Bool))
    (Φ : CPTPChannel (Fin a → Bool) (Fin b → Bool)) :
    rightWire pref (Ψ.comp Φ) = (rightWire pref Ψ).comp (rightWire pref Φ) := by
  apply CPTPChannel.ext; ext M u v
  simp only [rightWire, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

private theorem eval_id_tensor_eq_rightWire (pref : ℕ) {a b : ℕ} (Q : QProg a b) :
    ((QProg.id pref).tensor Q).eval = rightWire pref Q.eval := by
  dsimp only [rightWire]
  rw [QProg.eval_tensor, QProg.eval_id, CPTPChannel.tensor_id_left]

private theorem rightWire_comp_dephase_eq {pref a b : ℕ}
    (Φ₁ Φ₂ : CPTPChannel (Fin a → Bool) (Fin b → Bool))
    (h : ∀ x : Fin a → Bool, Φ₁.applyState (basisState x) = Φ₂.applyState (basisState x)) :
    (rightWire pref Φ₁).comp (rightWire pref (QProg.dephase a).eval) =
      (rightWire pref Φ₂).comp (rightWire pref (QProg.dephase a).eval) := by
  rw [← rightWire_comp, ← rightWire_comp]
  congr 1
  exact comp_dephase_eq_of_basisState Φ₁ Φ₂ h

private theorem eval_liftPrefPastLeftEquiv_joinState {ctW prefW w : ℕ}
    (σ : QubitState ctW) (ρ : QubitState (prefW + w)) :
    (QProg.reindex (liftPrefPastLeftEquiv ctW prefW w)).eval.applyState (joinState σ ρ) =
      (rightWire prefW (prependStateChannel σ)).applyState ρ := by
  apply DensityState.ext; ext p q
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
    submatrix_apply, joinState_mat, kroneckerMap_apply, rightWire, prependStateChannel,
    CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
    CPTPChannel.appendAncilla_toLinearMap, Equiv.symm_symm, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.of_apply]
  have hsp : ∀ z : Fin (prefW + (ctW + w)) → Bool,
      let z' := (bitEquiv (liftPrefPastLeftEquiv ctW prefW w)).symm z
      (splitBitsEquiv ctW (prefW + w) z').1 =
        (splitBitsEquiv ctW w (splitBitsEquiv prefW (ctW + w) z).2).1 ∧
      (splitBitsEquiv ctW (prefW + w) z').2 =
        appendBits (splitBitsEquiv prefW (ctW + w) z).1
          (splitBitsEquiv ctW w (splitBitsEquiv prefW (ctW + w) z).2).2 := fun z => by
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
        splitBitsEquiv_snd, liftPrefPastLeftEquiv, Equiv.trans_apply,
        Equiv.sumCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · rw [appendBits_fst]
        simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
          splitBitsEquiv_snd, liftPrefPastLeftEquiv, Equiv.trans_apply,
          Equiv.sumCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_apply_left]
      · rw [appendBits_snd]
        simp only [bitEquiv_symm_apply, splitBitsEquiv_snd,
          liftPrefPastLeftEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_fn_mk,
          Sum.map_inr, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
  rcases hsp p with ⟨hp1, hp2⟩
  rcases hsp q with ⟨hq1, hq2⟩
  rw [hp1, hp2, hq1, hq2]
  have hsym : ∀ z : Fin (prefW + (ctW + w)) → Bool,
      (splitBitsEquiv prefW w).symm
        ((splitBitsEquiv prefW (ctW + w) z).1,
         (splitBitsEquiv ctW w (splitBitsEquiv prefW (ctW + w) z).2).2) =
      appendBits (splitBitsEquiv prefW (ctW + w) z).1
        (splitBitsEquiv ctW w (splitBitsEquiv prefW (ctW + w) z).2).2 := fun z =>
    splitBitsEquiv_symm_apply _ _
  rw [hsym p, hsym q]
  ring

/-! ### Hybrid Slot Programs and Single-Slot Reduction Gadgets -/

/-- Single-slot label wrapper parameterized by an arbitrary 0-input program `inactProg`
producing the inactive ciphertext half (`S_lab.ℓ_m n → ctW + ctW`). -/
private noncomputable def nfSlotWithInactive (S_lab : QuantumEncScheme) (n : ℕ)
    (b : Bool) (actEk : Fin (S_lab.ℓ_ek n) → Bool) (inactProg : QProg 0 (S_lab.ℓ_ct n)) :
    QProg (S_lab.ℓ_m n) (S_lab.ℓ_ct n + S_lab.ℓ_ct n) :=
  let ctW := S_lab.ℓ_ct n
  let encAct : QProg (S_lab.ℓ_m n) ctW := (S_lab.enc n).fixParam actEk
  let addInact : QProg ctW (ctW + ctW) :=
    (QProg.reindex (finCongr (Nat.add_zero ctW).symm)).comp ((QProg.id ctW).tensor inactProg)
  if b then (encAct.comp addInact).comp (QProg.swap ctW ctW) else encAct.comp addInact

private theorem cost_nfSlotWithInactive_le (S_lab : QuantumEncScheme) (n : ℕ)
    (b : Bool) (actEk : Fin (S_lab.ℓ_ek n) → Bool) (inactProg : QProg 0 (S_lab.ℓ_ct n)) :
    (nfSlotWithInactive S_lab n b actEk inactProg).cost ≤
      5 * S_lab.ℓ_ek n + S_lab.ℓ_m n + 4 * S_lab.ℓ_ct n + (S_lab.enc n).cost +
        inactProg.cost + 1 := by
  dsimp only [nfSlotWithInactive]
  have hfp : ((S_lab.enc n).fixParam actEk).cost =
      S_lab.ℓ_m n + 5 * S_lab.ℓ_ek n + (S_lab.enc n).cost := by
    rw [QProg.cost_fixParam, QProg.fixParamCost_eq]
  split_ifs <;>
    simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
      QProg.cost_swap, hfp] <;> omega

private theorem eval_nfSlotWithInactive_basisState (S_lab : QuantumEncScheme) (n : ℕ)
    (b : Bool) (actEk : Fin (S_lab.ℓ_ek n) → Bool) (inactProg : QProg 0 (S_lab.ℓ_ct n))
    (lab : Fin (S_lab.ℓ_m n) → Bool) :
    (nfSlotWithInactive S_lab n b actEk inactProg).eval.applyState (basisState lab) =
      if b then
        joinState (inactProg.eval.applyState (zeroState 0)) (S_lab.encState n actEk lab)
      else
        joinState (S_lab.encState n actEk lab) (inactProg.eval.applyState (zeroState 0)) := by
  have hadd : ∀ ρ : QubitState (S_lab.ℓ_ct n),
      ((QProg.reindex (finCongr (Nat.add_zero (S_lab.ℓ_ct n)).symm)).comp
        ((QProg.id (S_lab.ℓ_ct n)).tensor inactProg)).eval.applyState ρ =
        joinState ρ (inactProg.eval.applyState (zeroState 0)) := fun ρ => by
    have hre : (QProg.reindex (finCongr (Nat.add_zero (S_lab.ℓ_ct n)).symm)).eval.applyState ρ =
        joinState ρ (zeroState 0) := by
      apply DensityState.ext; ext u v
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
      have h1 : ∀ z : Fin (S_lab.ℓ_ct n + 0) → Bool,
          (bitEquiv (finCongr (Nat.add_zero (S_lab.ℓ_ct n)).symm)).symm z =
            (splitBitsEquiv (S_lab.ℓ_ct n) 0 z).1 := fun z => funext fun i => by
        simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext (by simp))
      have h2 : ∀ z : Fin (S_lab.ℓ_ct n + 0) → Bool,
          (splitBitsEquiv (S_lab.ℓ_ct n) 0 z).2 = fun _ => false := fun _ =>
        Subsingleton.elim _ _
      rw [h1 u, h1 v, h2 u, h2 v]; simp
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, hre, QProg.eval_tensor_joinState,
      QProg.eval_id, CPTPChannel.id_applyState]
  have henc : ((S_lab.enc n).fixParam actEk).eval.applyState (basisState lab) =
      S_lab.encState n actEk lab := by
    rw [QProg.eval_fixParam_applyState, joinState_basisState, QuantumEncScheme.encState_eq]
  have hadd' :
      ((QProg.id (S_lab.ℓ_ct n)).tensor inactProg).eval.applyState
        ((QProg.reindex (finCongr (Nat.add_zero (S_lab.ℓ_ct n)).symm)).eval.applyState
          (S_lab.encState n actEk lab)) =
      joinState (S_lab.encState n actEk lab) (inactProg.eval.applyState (zeroState 0)) := by
    simpa only [QProg.eval_comp, CPTPChannel.comp_applyState] using
      hadd (S_lab.encState n actEk lab)
  dsimp only [nfSlotWithInactive]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, QProg.eval_comp, CPTPChannel.comp_applyState,
      henc, hadd']
  · simp only [↓reduceIte, QProg.eval_comp, CPTPChannel.comp_applyState, henc, hadd',
      QProg.eval_swap_joinState]

private theorem eval_encZeroProg (S_lab : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S_lab.ℓ_ek n) → Bool) :
    ((prepareZeros (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam ek)).eval.applyState (zeroState 0) =
      S_lab.encState n ek (fun _ => false) := by
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, eval_prepareZeros, zeroState_eq,
    QProg.eval_fixParam_applyState, joinState_basisState, QuantumEncScheme.encState_eq]

/-- Hybrid `r` multi-slot label wrapper (`0 ≤ r ≤ ℓ`): slots `i < r` fill their inactive half
with `maxMixedQubits (S_lab.ℓ_ct n)` (Construction 2), while slots `i ≥ r` fill their inactive
half with `S_lab.encState n inactEk_i 0` (Construction 1). -/
noncomputable def nfHybSlotProg (S_lab : QuantumEncScheme) (n ℓ : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (r : ℕ) :
    QProg (ℓ * S_lab.ℓ_m n) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  QProg.foldTensor ℓ fun i =>
    let actEk := if dk1 i then (ekPairs i).2 else (ekPairs i).1
    let inactEk := if dk1 i then (ekPairs i).1 else (ekPairs i).2
    let inactProg : QProg 0 (S_lab.ℓ_ct n) :=
      if i.val < r then QProg.prepareMaxMixed (S_lab.ℓ_ct n)
      else (prepareZeros (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam inactEk)
    nfSlotWithInactive S_lab n (dk1 i) actEk inactProg

/-- Placeholder multi-slot label wrapper for target slot `k : Fin ℓ`: identical to
`nfHybSlotProg ... k.val`, except slot `k`'s inactive half holds `zeroState (S_lab.ℓ_ct n)`. -/
noncomputable def nfHybSlotPlaceholderProg (S_lab : QuantumEncScheme) (n ℓ : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ) :
    QProg (ℓ * S_lab.ℓ_m n) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  QProg.foldTensor ℓ fun i =>
    let actEk := if dk1 i then (ekPairs i).2 else (ekPairs i).1
    let inactEk := if dk1 i then (ekPairs i).1 else (ekPairs i).2
    let inactProg : QProg 0 (S_lab.ℓ_ct n) :=
      if i.val < k.val then QProg.prepareMaxMixed (S_lab.ℓ_ct n)
      else if i = k then prepareZeros (S_lab.ℓ_ct n)
      else (prepareZeros (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam inactEk)
    nfSlotWithInactive S_lab n (dk1 i) actEk inactProg

/-- `nfHybSlotPlaceholderProg` does not depend on slot `k`'s inactive encryption key. -/
theorem nfHybSlotPlaceholderProg_congr_inact (S_lab : QuantumEncScheme) (n ℓ : ℕ)
    (ekPairs₁ ekPairs₂ : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ)
    (hact : (if dk1 k then (ekPairs₁ k).2 else (ekPairs₁ k).1) =
      (if dk1 k then (ekPairs₂ k).2 else (ekPairs₂ k).1))
    (hne : ∀ i : Fin ℓ, i ≠ k → ekPairs₁ i = ekPairs₂ i) :
    nfHybSlotPlaceholderProg S_lab n ℓ ekPairs₁ dk1 k =
      nfHybSlotPlaceholderProg S_lab n ℓ ekPairs₂ dk1 k := by
  dsimp only [nfHybSlotPlaceholderProg]
  congr 1; funext i
  by_cases hik : i = k
  · subst hik
    have hlt : ¬(i.val < i.val) := Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte]
    rw [hact]
  · rw [hne i hik]

/-- Polynomial cost bound for `nfHybSlotPlaceholderProg`. -/
theorem cost_nfHybSlotPlaceholderProg_le (S_lab : QuantumEncScheme) (n ℓ : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ) :
    (nfHybSlotPlaceholderProg S_lab n ℓ ekPairs dk1 k).cost ≤
      20 * (ℓ + 1) * (ℓ + 1) *
        (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1) := by
  dsimp only [nfHybSlotPlaceholderProg]
  set M := S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1
  let slotFn : Fin ℓ → QProg (S_lab.ℓ_m n) (S_lab.ℓ_ct n + S_lab.ℓ_ct n) := fun i =>
    nfSlotWithInactive S_lab n (dk1 i) (if dk1 i then (ekPairs i).2 else (ekPairs i).1)
      (if i.val < k.val then QProg.prepareMaxMixed (S_lab.ℓ_ct n)
       else if i = k then prepareZeros (S_lab.ℓ_ct n)
       else (prepareZeros (S_lab.ℓ_m n)).comp
         ((S_lab.enc n).fixParam (if dk1 i then (ekPairs i).1 else (ekPairs i).2)))
  have hfold := QProg.cost_foldTensor ℓ slotFn
  have hsum : (∑ i : Fin ℓ, (slotFn i).cost) ≤ ℓ * (12 * M) := by
    calc ∑ i : Fin ℓ, (slotFn i).cost
        ≤ ∑ _i : Fin ℓ, (12 * M) := Finset.sum_le_sum fun i _ => by
            dsimp only [slotFn]
            have h1 := cost_nfSlotWithInactive_le S_lab n (dk1 i)
              (if dk1 i then (ekPairs i).2 else (ekPairs i).1)
              (if i.val < k.val then QProg.prepareMaxMixed (S_lab.ℓ_ct n)
               else if i = k then prepareZeros (S_lab.ℓ_ct n)
               else (prepareZeros (S_lab.ℓ_m n)).comp
                 ((S_lab.enc n).fixParam (if dk1 i then (ekPairs i).1 else (ekPairs i).2)))
            have hinact : (if i.val < k.val then QProg.prepareMaxMixed (S_lab.ℓ_ct n)
                else if i = k then prepareZeros (S_lab.ℓ_ct n)
                else (prepareZeros (S_lab.ℓ_m n)).comp
                  ((S_lab.enc n).fixParam
                    (if dk1 i then (ekPairs i).1 else (ekPairs i).2))).cost ≤ 6 * M := by
              by_cases hlt : i.val < k.val
              · simp only [hlt, ↓reduceIte]
                have := QProg.cost_prepareMaxMixed (S_lab.ℓ_ct n); omega
              · simp only [hlt, ↓reduceIte]
                by_cases heq : i = k
                · simp only [heq, ↓reduceIte]
                  have := cost_prepareZeros (S_lab.ℓ_ct n); omega
                · simp only [heq, ↓reduceIte, QProg.cost_comp]
                  have h0 := cost_prepareZeros (S_lab.ℓ_m n)
                  have hfp : ((S_lab.enc n).fixParam
                      (if dk1 i then (ekPairs i).1 else (ekPairs i).2)).cost =
                      S_lab.ℓ_m n + 5 * S_lab.ℓ_ek n + (S_lab.enc n).cost := by
                    rw [QProg.cost_fixParam, QProg.fixParamCost_eq]
                  omega
            omega
      _ = ℓ * (12 * M) := by simp
  let Q := (ℓ + 1) * (ℓ + 1) * M
  have hℓ_le : ℓ ≤ (ℓ + 1) * (ℓ + 1) :=
    le_trans (Nat.le_succ ℓ) (Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ))
  have hℓℓ_le : ℓ * ℓ ≤ (ℓ + 1) * (ℓ + 1) := Nat.mul_le_mul (Nat.le_succ ℓ) (Nat.le_succ ℓ)
  have hℓQ : ℓ * M ≤ Q := Nat.mul_le_mul_right M hℓ_le
  have hℓℓQ : ℓ * ℓ * M ≤ Q := Nat.mul_le_mul_right M hℓℓ_le
  have h1 : ℓ * (12 * M) ≤ 12 * Q :=
    calc ℓ * (12 * M) = 12 * (ℓ * M) := by ring
      _ ≤ 12 * Q := Nat.mul_le_mul_left 12 hℓQ
  have h2 : ℓ * (ℓ * S_lab.ℓ_m n + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) ≤ 4 * Q :=
    calc ℓ * (ℓ * S_lab.ℓ_m n + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))
        ≤ ℓ * (ℓ * M + ℓ * (2 * M)) := by
            refine Nat.mul_le_mul_left ℓ (Nat.add_le_add ?_ ?_)
            · exact Nat.mul_le_mul_left ℓ (by omega)
            · exact Nat.mul_le_mul_left ℓ (by omega)
      _ = 3 * (ℓ * ℓ * M) := by ring
      _ ≤ 4 * Q := by omega
  have h20 : 20 * (ℓ + 1) * (ℓ + 1) * M = 20 * Q := by dsimp only [Q]; ring
  change (QProg.foldTensor ℓ slotFn).cost ≤ 20 * (ℓ + 1) * (ℓ + 1) * M
  rw [h20]
  omega

/-- Named width equality for `D.encodeCoreProg n (constMsgTemplate ...)` so `QProg.reindex`
preserves transparency at `implicit` level. -/
theorem nfEncCoreOutW_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) =
      expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n := rfl

private theorem eval_nfSlotSwap_basisState (S_lab : QuantumEncScheme) (n ℓ : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ) (isMixed : Bool)
    (labVec : Fin (ℓ * S_lab.ℓ_m n) → Bool) :
    let ctW := S_lab.ℓ_ct n
    let inactEkK := if dk1 k then (ekPairs k).1 else (ekPairs k).2
    let σ : QubitState ctW :=
      if isMixed then maxMixedQubits ctW else S_lab.encState n inactEkK (fun _ => false)
    let swapAndDiscard : QProg (ctW + ℓ * (ctW + ctW)) (ℓ * (ctW + ctW)) :=
      (QProg.reindex (swapInactSlotEquiv ℓ ctW k (!dk1 k))).comp
        (((QProg.discard ctW).onLeft (ℓ * (ctW + ctW))).comp
          (QProg.reindex (finCongr (Nat.zero_add (ℓ * (ctW + ctW))))))
    (swapAndDiscard.eval.comp
      ((((QProg.id ctW).tensor (nfHybSlotPlaceholderProg S_lab n ℓ ekPairs dk1 k)).eval).comp
        (prependStateChannel σ))).applyState (basisState labVec) =
      (nfHybSlotProg S_lab n ℓ ekPairs dk1 (if isMixed then k.val + 1 else k.val)).eval.applyState
        (basisState labVec) := by
  intro ctW inactEkK σ swapAndDiscard
  set labBlk : Fin ℓ → Fin (S_lab.ℓ_m n) → Bool := (packBlocksEquiv ℓ (S_lab.ℓ_m n)).symm labVec
  have hlab : basisState labVec = foldTensorStates ℓ (fun i => basisState (labBlk i)) := by
    rw [foldTensorStates_basisState]
    exact congrArg basisState ((packBlocksEquiv ℓ (S_lab.ℓ_m n)).apply_symm_apply labVec).symm
  simp only [CPTPChannel.comp_applyState, prependStateChannel_applyState,
    QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState]
  rw [hlab]
  dsimp only [nfHybSlotPlaceholderProg, nfHybSlotProg]
  rw [QProg.eval_foldTensor_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
  let τ₀ : Fin ℓ → QubitState ctW := fun i =>
    let actEk := if dk1 i then (ekPairs i).2 else (ekPairs i).1
    let inactEk := if dk1 i then (ekPairs i).1 else (ekPairs i).2
    let inactSt : QubitState ctW :=
      if i.val < k.val then maxMixedQubits ctW
      else if i = k then zeroState ctW
      else S_lab.encState n inactEk (fun _ => false)
    if dk1 i then inactSt else S_lab.encState n actEk (labBlk i)
  let τ₁ : Fin ℓ → QubitState ctW := fun i =>
    let actEk := if dk1 i then (ekPairs i).2 else (ekPairs i).1
    let inactEk := if dk1 i then (ekPairs i).1 else (ekPairs i).2
    let inactSt : QubitState ctW :=
      if i.val < k.val then maxMixedQubits ctW
      else if i = k then zeroState ctW
      else S_lab.encState n inactEk (fun _ => false)
    if dk1 i then S_lab.encState n actEk (labBlk i) else inactSt
  have hph : (fun i : Fin ℓ =>
      (nfSlotWithInactive S_lab n (dk1 i) (if dk1 i then (ekPairs i).2 else (ekPairs i).1)
        (if i.val < k.val then QProg.prepareMaxMixed ctW
         else if i = k then prepareZeros ctW
         else (prepareZeros (S_lab.ℓ_m n)).comp
           ((S_lab.enc n).fixParam
             (if dk1 i then (ekPairs i).1 else (ekPairs i).2)))).eval.applyState
        (basisState (labBlk i))) = fun i => joinState (τ₀ i) (τ₁ i) := by
    funext i
    rw [eval_nfSlotWithInactive_basisState]
    dsimp only [τ₀, τ₁]
    have hin : (if i.val < k.val then QProg.prepareMaxMixed ctW
        else if i = k then prepareZeros ctW
        else (prepareZeros (S_lab.ℓ_m n)).comp
          ((S_lab.enc n).fixParam (if dk1 i then (ekPairs i).1 else (ekPairs i).2))).eval.applyState
          (zeroState 0) =
        (if i.val < k.val then maxMixedQubits ctW
         else if i = k then zeroState ctW
         else S_lab.encState n (if dk1 i then (ekPairs i).1 else (ekPairs i).2)
           (fun _ => false)) := by
      by_cases hlt : i.val < k.val
      · simp only [hlt, ↓reduceIte]; exact QProg.eval_prepareMaxMixed ctW
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i = k
        · simp only [heq, ↓reduceIte]; exact eval_prepareZeros ctW
        · simp only [heq, ↓reduceIte]; exact eval_encZeroProg S_lab n _
    rw [hin]
    cases dk1 i <;> rfl
  rw [hph]
  dsimp only [swapAndDiscard]
  rw [eval_swapInactSlot_discard (ℓ := ℓ) (ctW := ctW) k (!dk1 k) σ τ₀ τ₁]
  congr 1; funext i
  rw [eval_nfSlotWithInactive_basisState]
  have hinR : (if i.val < (if isMixed then k.val + 1 else k.val) then
        QProg.prepareMaxMixed ctW
      else (prepareZeros (S_lab.ℓ_m n)).comp
        ((S_lab.enc n).fixParam (if dk1 i then (ekPairs i).1 else (ekPairs i).2))).eval.applyState
        (zeroState 0) =
      (if i.val < (if isMixed then k.val + 1 else k.val) then maxMixedQubits ctW
       else S_lab.encState n (if dk1 i then (ekPairs i).1 else (ekPairs i).2)
         (fun _ => false)) := by
    by_cases hlt : i.val < (if isMixed then k.val + 1 else k.val)
    · simp only [hlt, ↓reduceIte]; exact QProg.eval_prepareMaxMixed ctW
    · simp only [hlt, ↓reduceIte]; exact eval_encZeroProg S_lab n _
  rw [hinR]
  by_cases hik : i = k
  · subst hik
    dsimp only [τ₀, τ₁, σ, inactEkK]
    cases dk1 i <;> cases isMixed <;> simp
  · have hne_val : i.val ≠ k.val := fun h => hik (Fin.ext h)
    have hlt_iff : (i.val < if isMixed then k.val + 1 else k.val) ↔ i.val < k.val := by
      cases isMixed
      · simp
      · simp; omega
    dsimp only [τ₀, τ₁]
    simp only [hik, ↓reduceIte, hlt_iff]
    cases dk1 i <;> rfl

/-- Hybrid `r` encryption oracle for Corollary 3.8 (`0 ≤ r ≤ S1.ℓ_dk n`). -/
noncomputable def nfHybEncOracle
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (r : ℕ) :
    (Fin (ℓ_m n) → Bool) → QubitState
      (expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
          (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)) := fun m =>
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let core : QubitState (prefW + S1.ℓ_dk n * S_lab.ℓ_m n) :=
    (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n))).eval.applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))))
  ((QProg.id prefW).tensor (nfHybSlotProg S_lab n (S1.ℓ_dk n) ekPairs dk1 r)).eval.applyState core

/-- Endpoint `r = 0`: `nfHybEncOracle ... 0` equals Construction 1's `expandedScheme.encState`. -/
theorem nfHybEncOracle_zero_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (m : Fin (ℓ_m n) → Bool) :
    nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs dk1 0 m =
      (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n
        (appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
          (fun i => appendBits (ekPairs i).1 (ekPairs i).2)) dk1) m := by
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let ℓ := S1.ℓ_dk n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let ekW := S_re.ℓ_ek n
  let cL := S_lab.ℓ_m n
  let ekPacked := packBlocksEquiv ℓ (ekW + ekW) (fun i => appendBits (ekPairs i).1 (ekPairs i).2)
  rw [expandedScheme_encState_eq]
  dsimp only [nfHybEncOracle]
  have hre_id : (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n))).eval =
      CPTPChannel.id := by
    rw [QProg.eval_reindex]
    erw [bitEquiv_finCongr_refl]
    exact reindex_refl
  let innerWrap : QProg (ℓ * cL) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    (((((QProg.id (ℓ * (ekW + ekW))).tensor
        (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor (QProg.id (ℓ * cL))).comp
      (QProg.reindex (interleaveTriplesEquiv ℓ (ekW + ekW) 1 cL))).comp
        (QProg.foldTensor ℓ fun _ => encSlotPairProg S_lab n)).fixParam (appendBits ekPacked dk1)
  have hwrap : ∀ σ : QubitState (prefW + ℓ * cL),
      (encWrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits ekPacked dk1)) σ) =
      ((QProg.id prefW).tensor innerWrap).eval.applyState σ := fun σ => by
    rw [← QProg.eval_fixParam_applyState (encWrapLabelsProg S_lab n ℓ prefW),
      eval_encWrapLabelsProg_fixParam]
    dsimp only [innerWrap]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState σ)
      ((eval_liftPrefix_comp_tensor_fixParam (a := ℓ * (ekW + ekW)) (b := ℓ) (pref := prefW)
        (c := ℓ * cL) (appendBits ekPacked dk1) _).trans
        (eval_id_tensor_eq_wireOnRight prefW _).symm)
  have hcore_deph :
      ((QProg.id prefW).tensor (QProg.dephase (ℓ * cL))).eval.applyState
        ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
          (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n)))) =
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))) := by
    erw [← CPTPChannel.comp_applyState]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState _)
      (D.eval_encodeCoreProg_dephase_labels n (constMsgTemplate S1 h1_m ℓ_m n))
  have hbasis : ∀ labVec : Fin (ℓ * cL) → Bool,
      (nfHybSlotProg S_lab n ℓ ekPairs dk1 0).eval.applyState (basisState labVec) =
        innerWrap.eval.applyState (basisState labVec) := fun labVec => by
    set labBlk : Fin ℓ → Fin cL → Bool := (packBlocksEquiv ℓ cL).symm labVec
    have hlab : basisState labVec = foldTensorStates ℓ (fun i => basisState (labBlk i)) := by
      rw [foldTensorStates_basisState]
      exact congrArg basisState ((packBlocksEquiv ℓ cL).apply_symm_apply labVec).symm
    dsimp only [nfHybSlotProg, innerWrap]
    rw [QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState]
    have hprep : (((QProg.id (ℓ * (ekW + ekW))).tensor
          (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
            (QProg.id (ℓ * cL))).eval.applyState
          (joinState (basisState (appendBits ekPacked dk1)) (basisState labVec)) =
        joinState
          (joinState
            (foldTensorStates ℓ fun i => basisState (appendBits (ekPairs i).1 (ekPairs i).2))
            (foldTensorStates ℓ fun i => basisState (fun _ : Fin 1 => dk1 i)))
          (foldTensorStates ℓ fun i => basisState (labBlk i)) := by
      rw [← joinState_basisState ekPacked dk1, QProg.eval_tensor_joinState,
        QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
        QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_reindex_basisState,
        foldTensorStates_basisState, foldTensorStates_basisState, ← hlab]
      congr 2; congr 1
      ext j; rw [bitEquiv_apply]
      have hjLt : j.val < ℓ := by have := j.isLt; omega
      have hj : j = ⟨(⟨j.val, hjLt⟩ : Fin ℓ).val * 1 + (0 : Fin 1).val, by omega⟩ := by
        apply Fin.ext; simp
      conv_rhs => rw [hj]
      rw [packBlocksEquiv_apply_block (k := ℓ) (w := 1)]
      exact congrArg dk1 (Fin.ext (by simp))
    rw [hprep, eval_reindex_interleaveTriples_foldTensorStates, hlab]
    erw [QProg.eval_foldTensor_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
    congr 1; funext i
    rw [eval_nfSlotWithInactive_basisState]
    erw [eval_encSlotPairProg_basisState]
    have h0lt : ¬(i.val < 0) := Nat.not_lt_zero _
    simp only [h0lt, ↓reduceIte, eval_encZeroProg]
    cases dk1 i <;> rfl
  erw [hre_id, CPTPChannel.id_applyState, hwrap]
  let ρCore : QubitState (prefW + ℓ * cL) :=
    (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
      (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n)))
  change ((QProg.id prefW).tensor (nfHybSlotProg S_lab n ℓ ekPairs dk1 0)).eval.applyState ρCore =
    ((QProg.id prefW).tensor innerWrap).eval.applyState ρCore
  have hcd : ((QProg.id prefW).tensor (QProg.dephase (ℓ * cL))).eval.applyState ρCore = ρCore :=
    hcore_deph
  conv_lhs => rw [← hcd]
  conv_rhs => rw [← hcd]
  rw [← CPTPChannel.comp_applyState, ← CPTPChannel.comp_applyState,
    eval_id_tensor_eq_rightWire, eval_id_tensor_eq_rightWire, eval_id_tensor_eq_rightWire]
  exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState ρCore)
    (rightWire_comp_dephase_eq _ _ hbasis)

/-- Endpoint `r = S1.ℓ_dk n`: `nfHybEncOracle ... ℓ` equals Construction 2's
`normalFormExpandedScheme.encState` whenever `S_re` is normal-form on the active keys. -/
theorem nfHybEncOracle_full_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (skBlocks : Fin (S1.ℓ_dk n * S_re.ℓ_dk n) → Bool)
    (dk1 : Fin (S1.ℓ_dk n) → Bool)
    (hact : bitEquiv (finCongr (congrArg (S1.ℓ_dk n * ·) (congrFun hre_ekdk n).symm)) skBlocks =
      packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n)
        (fun i => if dk1 i then (ekPairs i).2 else (ekPairs i).1))
    (m : Fin (ℓ_m n) → Bool) :
    nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs dk1 (S1.ℓ_dk n) m =
      (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
        (appendBits skBlocks dk1) m := by
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let ℓ := S1.ℓ_dk n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let ekW := S_re.ℓ_ek n
  let cL := S_lab.ℓ_m n
  let ekAct := packBlocksEquiv ℓ ekW (fun i => if dk1 i then (ekPairs i).2 else (ekPairs i).1)
  rw [normalFormExpandedScheme_encState_eq, hact]
  dsimp only [nfHybEncOracle]
  have hre_id : (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n))).eval =
      CPTPChannel.id := by
    rw [QProg.eval_reindex]
    erw [bitEquiv_finCongr_refl]
    exact reindex_refl
  let innerWrap : QProg (ℓ * cL) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    (((((QProg.id (ℓ * ekW)).tensor
        (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor (QProg.id (ℓ * cL))).comp
      (QProg.reindex (interleaveTriplesEquiv ℓ ekW 1 cL))).comp
        (QProg.foldTensor ℓ fun _ => nfEncSlotPairProg S_lab n)).fixParam (appendBits ekAct dk1)
  have hwrap : ∀ σ : QubitState (prefW + ℓ * cL),
      (nfEncWrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits ekAct dk1)) σ) =
      ((QProg.id prefW).tensor innerWrap).eval.applyState σ := fun σ => by
    rw [← QProg.eval_fixParam_applyState (nfEncWrapLabelsProg S_lab n ℓ prefW),
      eval_nfEncWrapLabelsProg_fixParam]
    dsimp only [innerWrap]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState σ)
      ((eval_liftPrefix_comp_tensor_fixParam (a := ℓ * ekW) (b := ℓ) (pref := prefW)
        (c := ℓ * cL) (appendBits ekAct dk1) _).trans
        (eval_id_tensor_eq_wireOnRight prefW _).symm)
  have hcore_deph :
      ((QProg.id prefW).tensor (QProg.dephase (ℓ * cL))).eval.applyState
        ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
          (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n)))) =
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))) := by
    erw [← CPTPChannel.comp_applyState]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState _)
      (D.eval_encodeCoreProg_dephase_labels n (constMsgTemplate S1 h1_m ℓ_m n))
  have hbasis : ∀ labVec : Fin (ℓ * cL) → Bool,
      (nfHybSlotProg S_lab n ℓ ekPairs dk1 ℓ).eval.applyState (basisState labVec) =
        innerWrap.eval.applyState (basisState labVec) := fun labVec => by
    set labBlk : Fin ℓ → Fin cL → Bool := (packBlocksEquiv ℓ cL).symm labVec
    have hlab : basisState labVec = foldTensorStates ℓ (fun i => basisState (labBlk i)) := by
      rw [foldTensorStates_basisState]
      exact congrArg basisState ((packBlocksEquiv ℓ cL).apply_symm_apply labVec).symm
    dsimp only [nfHybSlotProg, innerWrap]
    rw [QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState]
    have hprep : (((QProg.id (ℓ * ekW)).tensor
          (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
            (QProg.id (ℓ * cL))).eval.applyState
          (joinState (basisState (appendBits ekAct dk1)) (basisState labVec)) =
        joinState
          (joinState (foldTensorStates ℓ fun i =>
              basisState (if dk1 i then (ekPairs i).2 else (ekPairs i).1))
            (foldTensorStates ℓ fun i => basisState (fun _ : Fin 1 => dk1 i)))
          (foldTensorStates ℓ fun i => basisState (labBlk i)) := by
      rw [← joinState_basisState ekAct dk1, QProg.eval_tensor_joinState,
        QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
        QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_reindex_basisState,
        foldTensorStates_basisState, foldTensorStates_basisState, ← hlab]
      congr 2; congr 1
      ext j; rw [bitEquiv_apply]
      have hjLt : j.val < ℓ := by have := j.isLt; omega
      have hj : j = ⟨(⟨j.val, hjLt⟩ : Fin ℓ).val * 1 + (0 : Fin 1).val, by omega⟩ := by
        apply Fin.ext; simp
      conv_rhs => rw [hj]
      rw [packBlocksEquiv_apply_block (k := ℓ) (w := 1)]
      exact congrArg dk1 (Fin.ext (by simp))
    rw [hprep, eval_reindex_interleaveTriples_foldTensorStates, hlab]
    erw [QProg.eval_foldTensor_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
    congr 1; funext i
    rw [eval_nfSlotWithInactive_basisState]
    erw [eval_nfEncSlotPairProg_basisState]
    simp only [i.isLt, ↓reduceIte, QProg.eval_prepareMaxMixed]
    rfl
  erw [hre_id, CPTPChannel.id_applyState, hwrap]
  let ρCore : QubitState (prefW + ℓ * cL) :=
    (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
      (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n)))
  change ((QProg.id prefW).tensor (nfHybSlotProg S_lab n ℓ ekPairs dk1 ℓ)).eval.applyState ρCore =
    ((QProg.id prefW).tensor innerWrap).eval.applyState ρCore
  have hcd : ((QProg.id prefW).tensor (QProg.dephase (ℓ * cL))).eval.applyState ρCore = ρCore :=
    hcore_deph
  conv_lhs => rw [← hcd]
  conv_rhs => rw [← hcd]
  rw [← CPTPChannel.comp_applyState, ← CPTPChannel.comp_applyState,
    eval_id_tensor_eq_rightWire, eval_id_tensor_eq_rightWire, eval_id_tensor_eq_rightWire]
  exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState ρCore)
    (rightWire_comp_dephase_eq _ _ hbasis)

/-- Encryption-query splitter for the pseudorandomness hybrid: prepends `0^{S_lab.ℓ_m n}` in front
of `m` (`mW → labM + mW`). -/
noncomputable def nfEncSplitProg (labM mW : ℕ) : QProg mW (labM + mW) :=
  (QProg.reindex (finCongr (Nat.zero_add mW).symm)).comp
    ((prepareZeros labM).tensor (QProg.id mW))

/-- Polynomial cost bound for `nfEncSplitProg`. -/
theorem cost_nfEncSplitProg_le (labM mW : ℕ) :
    (nfEncSplitProg labM mW).cost ≤ 2 * labM + mW + 1 := by
  dsimp only [nfEncSplitProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
  have := cost_prepareZeros labM
  omega

/-- Action of `nfEncSplitProg` on basis message `m`. -/
theorem eval_nfEncSplitProg_basisState (labM mW : ℕ) (m : Fin mW → Bool) :
    (nfEncSplitProg labM mW).eval.applyState (basisState m) =
      joinState (basisState (fun _ : Fin labM => false)) (basisState m) := by
  dsimp only [nfEncSplitProg]
  have h0 : (QProg.reindex (finCongr (Nat.zero_add mW).symm)).eval.applyState (basisState m) =
      joinState (zeroState 0) (basisState m) := by
    apply DensityState.ext; ext u v
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have h1 : ∀ z : Fin (0 + mW) → Bool,
        (splitBitsEquiv 0 mW z).1 = fun _ => false := fun _ => Subsingleton.elim _ _
    have h2 : ∀ z : Fin (0 + mW) → Bool,
        (bitEquiv (finCongr (Nat.zero_add mW).symm)).symm z = (splitBitsEquiv 0 mW z).2 :=
      fun z => funext fun i => by
        simp only [bitEquiv_symm_apply, splitBitsEquiv_snd]
        exact congrArg z (Fin.ext (by simp))
    rw [h1 u, h1 v, h2 u, h2 v]; simp
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, h0, QProg.eval_tensor_joinState,
    eval_prepareZeros, zeroState_eq, QProg.eval_id, CPTPChannel.id_applyState]

/-- Challenge-query splitter for the pseudorandomness hybrid: picks `m_b` from `(m₀, m₁)` and
prepends `0^{S_lab.ℓ_m n}` (`mW + mW → labM + mW`). -/
noncomputable def nfChalSplitProg (labM mW : ℕ) (b : Bool) : QProg (mW + mW) (labM + mW) :=
  (if b then (QProg.swap mW mW).comp (QProg.traceRight mW mW) else QProg.traceRight mW mW).comp
    (nfEncSplitProg labM mW)

/-- Polynomial cost bound for `nfChalSplitProg`. -/
theorem cost_nfChalSplitProg_le (labM mW : ℕ) (b : Bool) :
    (nfChalSplitProg labM mW b).cost ≤ 2 * labM + 5 * mW + 1 := by
  dsimp only [nfChalSplitProg]
  have h1 := cost_nfEncSplitProg_le labM mW
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, QProg.cost_comp, QProg.cost_swap,
    QProg.cost_traceRight] <;> omega

/-- Action of `nfChalSplitProg` on basis challenge pair `(m₀, m₁)`. -/
theorem eval_nfChalSplitProg_basisState (labM mW : ℕ) (b : Bool)
    (mm : Fin (mW + mW) → Bool) :
    (nfChalSplitProg labM mW b).eval.applyState (basisState mm) =
      joinState (basisState (fun _ : Fin labM => false))
        (basisState (if b then (splitBitsEquiv mW mW mm).2 else (splitBitsEquiv mW mW mm).1)) := by
  dsimp only [nfChalSplitProg]
  have hsp : mm = appendBits (splitBitsEquiv mW mW mm).1 (splitBitsEquiv mW mW mm).2 := by
    rw [← splitBitsEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    conv_lhs => rw [hsp, ← joinState_basisState]
    rw [QProg.eval_traceRight_joinState, eval_nfEncSplitProg_basisState]
  · simp only [↓reduceIte, QProg.eval_comp, CPTPChannel.comp_applyState]
    conv_lhs => rw [hsp]
    rw [QProg.eval_swap_basisState, ← joinState_basisState, QProg.eval_traceRight_joinState,
      eval_nfEncSplitProg_basisState]

/-- Joiner program for step `k` of the pseudorandomness hybrid: takes `(σ : ctW, m : ℓ_m n)`,
evaluates `D.encodeCoreProg` on `(m, dk1, 0)`, wraps all slots with a `0` placeholder at slot `k`'s
inactive half, swaps `σ` into that inactive half, and discards the placeholder. -/
@[expose]
noncomputable def nfEncJoinProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (k : Fin (S1.ℓ_dk n)) :
    QProg ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n + ℓ_m n)
      (expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
          (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)) :=
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let ℓ := S1.ℓ_dk n
  let ctW := S_lab.ℓ_ct n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let encCoreWithDk1 : QProg (ℓ_m n) (prefW + ℓ * S_lab.ℓ_m n) :=
    (((QProg.swap ℓ (ℓ_m n)).comp
        ((QProg.appendZero (ℓ_m n + ℓ) (S1.ℓ_ct n)).comp
          (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)))).comp
      (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))).fixParam dk1
  let swapAndDiscard : QProg (ctW + ℓ * (ctW + ctW)) (ℓ * (ctW + ctW)) :=
    (QProg.reindex (swapInactSlotEquiv ℓ ctW k (!dk1 k))).comp
      (((QProg.discard ctW).onLeft (ℓ * (ctW + ctW))).comp
        (QProg.reindex (finCongr (Nat.zero_add (ℓ * (ctW + ctW))))))
  let rightPhase : QProg (ctW + ℓ * S_lab.ℓ_m n) (ℓ * (ctW + ctW)) :=
    ((QProg.id ctW).tensor (nfHybSlotPlaceholderProg S_lab n ℓ ekPairs dk1 k)).comp swapAndDiscard
  (((QProg.id ctW).tensor encCoreWithDk1).comp
    (QProg.reindex (liftPrefPastLeftEquiv ctW prefW (ℓ * S_lab.ℓ_m n)))).comp
    ((QProg.id prefW).tensor rightPhase)

/-- Cost upper bound on `nfEncJoinProg` in terms of `constMsgTemplate` and the slot placeholder. -/
theorem cost_nfEncJoinProg_le
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (k : Fin (S1.ℓ_dk n)) :
    let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
    let ℓ := S1.ℓ_dk n
    let ctW := S_lab.ℓ_ct n
    let prefW := expPrefixW S1 h1_m D ℓ_m n
    let coreBody : QProg (ℓ + ℓ_m n) (prefW + ℓ * S_lab.ℓ_m n) :=
      ((QProg.swap ℓ (ℓ_m n)).comp
        ((QProg.appendZero (ℓ_m n + ℓ) (S1.ℓ_ct n)).comp
          (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)))).comp
        (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))
    (nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs dk1 k).cost ≤
      (coreBody.fixParam dk1).cost +
      (ctW + prefW + ℓ * S_lab.ℓ_m n) +
      ((nfHybSlotPlaceholderProg S_lab n ℓ ekPairs dk1 k).cost +
        (4 * ctW + 4 * (ℓ * (ctW + ctW)))) := by
  dsimp only [nfEncJoinProg]
  simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_reindex,
    QProg.cost_onLeft, QProg.cost_discard, Nat.zero_add]
  omega

/-- `nfEncJoinProg` depends on `ekPairs` only through `nfHybSlotPlaceholderProg`. -/
theorem nfEncJoinProg_congr_placeholder
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs₁ ekPairs₂ : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (k : Fin (S1.ℓ_dk n))
    (hph : nfHybSlotPlaceholderProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
        ekPairs₁ dk1 k =
      nfHybSlotPlaceholderProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
        ekPairs₂ dk1 k) :
    nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs₁ dk1 k =
      nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs₂ dk1 k := by
  dsimp only [nfEncJoinProg]; rw [hph]

/-- Exact action of `nfEncJoinProg` on `(σ, m)`: produces `nfHybEncOracle ... k` on a real
encryption of `0` and `nfHybEncOracle ... (k + 1)` on `maxMixedQubits`. -/
theorem eval_nfEncJoinProg_joinState
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (k : Fin (S1.ℓ_dk n)) (isMixed : Bool)
    (m : Fin (ℓ_m n) → Bool) :
    let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
    let inactEkK := if dk1 k then (ekPairs k).1 else (ekPairs k).2
    let σ : QubitState (S_lab.ℓ_ct n) :=
      if isMixed then maxMixedQubits (S_lab.ℓ_ct n)
      else S_lab.encState n inactEkK (fun _ => false)
    (nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs dk1 k).eval.applyState
        (joinState σ (basisState m)) =
      nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs dk1
        (if isMixed then k.val + 1 else k.val) m := by
  intro S_lab inactEkK σ
  let ℓ := S1.ℓ_dk n
  let ctW := S_lab.ℓ_ct n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let core : QubitState (prefW + ℓ * S_lab.ℓ_m n) :=
    (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n))).eval.applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))))
  have hcore_eval :
      ((((QProg.swap ℓ (ℓ_m n)).comp
          ((QProg.appendZero (ℓ_m n + ℓ) (S1.ℓ_ct n)).comp
            (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)))).comp
        (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))).fixParam
          dk1).eval.applyState (basisState m) = core := by
    rw [QProg.eval_fixParam_applyState, joinState_basisState, QProg.eval_comp,
      CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_swap_basisState, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_appendZero_applyState]
  have hcore_deph :
      (rightWire prefW (QProg.dephase (ℓ * S_lab.ℓ_m n)).eval).applyState core = core := by
    have hre_id :
        (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n))).eval =
        CPTPChannel.id := by
      rw [QProg.eval_reindex]
      erw [bitEquiv_finCongr_refl]
      exact reindex_refl
    dsimp only [core]
    rw [← eval_id_tensor_eq_rightWire]
    erw [hre_id, CPTPChannel.id_applyState, ← CPTPChannel.comp_applyState]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState _)
      (D.eval_encodeCoreProg_dephase_labels n (constMsgTemplate S1 h1_m ℓ_m n))
  dsimp only [nfEncJoinProg, nfHybEncOracle]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState, hcore_eval,
    eval_liftPrefPastLeftEquiv_joinState, eval_id_tensor_eq_rightWire,
    eval_id_tensor_eq_rightWire]
  change (rightWire prefW _).applyState
      ((rightWire prefW (prependStateChannel σ)).applyState core) =
    (rightWire prefW (nfHybSlotProg S_lab n ℓ ekPairs dk1
      (if isMixed then k.val + 1 else k.val)).eval).applyState core
  conv_lhs => rw [← hcore_deph]
  conv_rhs => rw [← hcore_deph]
  simp only [← CPTPChannel.comp_applyState, ← rightWire_comp]
  refine congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState core) ?_
  rw [← CPTPChannel.comp_assoc]
  congr 1
  refine comp_dephase_eq_of_basisState _ _ fun labVec => ?_
  have hs := eval_nfSlotSwap_basisState S_lab n ℓ ekPairs dk1 k isMixed labVec
  dsimp only [S_lab, ℓ, ctW, σ, inactEkK] at hs ⊢
  simp only [QProg.eval_comp, CPTPChannel.comp_assoc] at hs ⊢
  exact hs

/-- Update the inactive key of slot `k : Fin ℓ` inside a pair-of-keys vector, leaving the active
key of slot `k` and all other slots untouched. -/
@[expose]
def nfUpdateInactKey {S_re : QuantumEncScheme} {n ℓ : ℕ}
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ)
    (keys : Fin ℓ → ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)))
    (kStar : (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) :
    Fin ℓ → ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) :=
  Function.update keys k (if dk1 k then (kStar, (keys k).2) else ((keys k).1, kStar))

/-- Value of `nfUpdateInactKey` at the updated slot `k`. -/
theorem nfUpdateInactKey_self {S_re : QuantumEncScheme} {n ℓ : ℕ}
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ)
    (keys : Fin ℓ → ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)))
    (kStar : (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) :
    nfUpdateInactKey dk1 k keys kStar k =
      if dk1 k then (kStar, (keys k).2) else ((keys k).1, kStar) := by
  dsimp only [nfUpdateInactKey]; exact Function.update_self k _ keys

/-- Value of `nfUpdateInactKey` at any slot `i ≠ k`. -/
theorem nfUpdateInactKey_of_ne {S_re : QuantumEncScheme} {n ℓ : ℕ}
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ)
    (keys : Fin ℓ → ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)))
    (kStar : (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))
    {i : Fin ℓ} (hi : i ≠ k) :
    nfUpdateInactKey dk1 k keys kStar i = keys i := by
  dsimp only [nfUpdateInactKey]; exact Function.update_of_ne hi _ keys

/-- Resampling one inactive slot key preserves expectation under the product key distribution. -/
theorem nfSum_updateInactKey {S_re : QuantumEncScheme} {n ℓ : ℕ}
    (dk1 : Fin ℓ → Bool) (k : Fin ℓ)
    (f : (Fin ℓ → ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))) → ℝ) :
    (∑ keys, (prodPMF (ι := Fin ℓ) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
        (∑ kStar, (S_re.genDist n kStar).toReal * f (nfUpdateInactKey dk1 k keys kStar))) =
      ∑ keys, (prodPMF (ι := Fin ℓ) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
        f keys := by
  let P := S_re.genDist n
  let Q := pairPMF P P
  let R := prodPMF (ι := Fin ℓ) Q
  let KPair := (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)
  let swapF (keys : Fin ℓ → KPair × KPair) (kStar : KPair) :
      (Fin ℓ → KPair × KPair) × KPair :=
    (nfUpdateInactKey dk1 k keys kStar, if dk1 k then (keys k).1 else (keys k).2)
  have hinv : ∀ keys kStar, swapF (swapF keys kStar).1 (swapF keys kStar).2 = (keys, kStar) := by
    intro keys kStar
    refine Prod.ext (funext fun i => ?_) ?_
    · by_cases hik : i = k
      · subst hik
        dsimp only [swapF, nfUpdateInactKey]
        simp only [Function.update_self]
        cases dk1 i <;> rfl
      · dsimp only [swapF, nfUpdateInactKey]
        simp only [Function.update_of_ne hik]
    · dsimp only [swapF, nfUpdateInactKey]
      simp only [Function.update_self]
      cases dk1 k <;> rfl
  let e : ((Fin ℓ → KPair × KPair) × KPair) ≃ ((Fin ℓ → KPair × KPair) × KPair) :=
    { toFun := fun p => swapF p.1 p.2
      invFun := fun p => swapF p.1 p.2
      left_inv := fun p => hinv p.1 p.2
      right_inv := fun p => hinv p.1 p.2 }
  have hwt : ∀ p : (Fin ℓ → KPair × KPair) × KPair,
      (R (e p).1).toReal * (P (e p).2).toReal = (R p.1).toReal * (P p.2).toReal := by
    intro ⟨keys, kStar⟩
    change (prodPMF (ι := Fin ℓ) (pairPMF (S_re.genDist n) (S_re.genDist n))
        (nfUpdateInactKey dk1 k keys kStar)).toReal *
      (S_re.genDist n (if dk1 k then (keys k).1 else (keys k).2)).toReal =
      (prodPMF (ι := Fin ℓ) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
      (S_re.genDist n kStar).toReal
    simp only [prodPMF_toReal]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have hrest : (∏ i ∈ Finset.univ.erase k,
          (pairPMF (S_re.genDist n) (S_re.genDist n)
            (nfUpdateInactKey dk1 k keys kStar i)).toReal) =
        ∏ i ∈ Finset.univ.erase k,
          (pairPMF (S_re.genDist n) (S_re.genDist n) (keys i)).toReal := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [nfUpdateInactKey, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [nfUpdateInactKey, Function.update_self]
    cases dk1 k <;> simp only [Bool.false_eq_true, ↓reduceIte, pairPMF_toReal] <;> ring
  calc (∑ keys, (R keys).toReal * ∑ kStar, (P kStar).toReal * f (nfUpdateInactKey dk1 k keys kStar))
      = ∑ p : (Fin ℓ → KPair × KPair) × KPair,
          ((R p.1).toReal * (P p.2).toReal) * f (e p).1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun keys _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun kStar _ => by
          dsimp only [e, swapF, Equiv.coe_fn_mk]; ring
    _ = ∑ p : (Fin ℓ → KPair × KPair) × KPair,
          ((R (e p).1).toReal * (P (e p).2).toReal) * f (e p).1 :=
        Finset.sum_congr rfl fun p _ => by rw [hwt p]
    _ = ∑ q : (Fin ℓ → KPair × KPair) × KPair,
          ((R q.1).toReal * (P q.2).toReal) * f q.1 :=
        Equiv.sum_comp e (fun q => ((R q.1).toReal * (P q.2).toReal) * f q.1)
    _ = ∑ keys, (R keys).toReal * f keys := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun keys _ => ?_
        have : (∑ kStar : KPair, ((R keys).toReal * (P kStar).toReal) * f keys) =
            (∑ kStar : KPair, (P kStar).toReal) * ((R keys).toReal * f keys) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun kStar _ => by ring
        rw [this, sum_pmf_toReal, one_mul]

end

end Papers.arxiv_2605_27647
