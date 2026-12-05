module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Clausecker, Florian Schintke,
   "Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort", arXiv:2607.05302,
   https://arxiv.org/abs/2607.05302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05302.FixupPhase

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise

/-!
# Radsort finalisation and full algorithm correctness (Section 2.4, Algorithms 2 & 7)

This module formalizes:

* Algorithm 7 (`swap` and `finalize`, `main.tex:584-619`) restoring the logically ordered blocks
  back into contiguous positions `A[0 .. n - 1]`, together with a public counterexample
  (`finalizeLiteral_jOut_counterexample`) showing that the literal sign typo `j_out = i_in - σ`
  on `main.tex:598` targets `T` instead of `A` and corrupts unread allocated blocks in `A`, and
  the repaired `j_out = i_in + σ` (matching the prose in Section 2.4, `main.tex:627,632,665`).
* Exact block-copy count bounds (`finalize_blockCopies_le`): Loop 1 copies `⌊n / b⌋` blocks at
  most twice each (`≤ 2 * ⌊n / b⌋` copies) and Loop 2 copies the remaining `f - σ - ⌊n / b⌋ ≤ σ`
  blocks directly from `T` once each.
* Algorithm 2 (`radSort`, `main.tex:124-136`): full multi-round Radsort (`setup`, `n_t` rounds
  of `sortPhase` + `fixupPhase`, and `finalize`) and end-to-end correctness theorems proving
  element-for-element equality with `lsdRadixSort`, permutation, lexicographic sortedness,
  stability, and a concrete non-degenerate witness (`radSort_nonvacuous_witness`).

## Main definitions

* `Papers.arxiv_2607_05302.invertPerm`: inverse permutation `π⁻¹` (Alg. 7, line 595).
* `Papers.arxiv_2607_05302.swapPerm`: permutation update of `swap` (Alg. 7, lines 587–591).
* `Papers.arxiv_2607_05302.pullBlockToA`: left-to-right element copy
  `A[k .. k + l - 1] ← blockat(j)[0 .. l - 1]`.
* `Papers.arxiv_2607_05302.FinalizeState`, `finalizeLoop1Step`, `finalizeLoop2Step`, `finalize`:
  Algorithm 7 (`main.tex:584-619`).
* `Papers.arxiv_2607_05302.radSort`: Algorithm 2 (`main.tex:124-136`).

## Main results

* `Papers.arxiv_2607_05302.finalizeLiteral_jOut_counterexample`: refutation of literal
  `j_out = i_in - σ` (`main.tex:598`).
* `Papers.arxiv_2607_05302.finalize_remaining_in_T`: after Loop 1, all remaining blocks
  `σ + ⌊n / b⌋ .. f - 1` reside in `T` (`π[i] < 2σ`).
* `Papers.arxiv_2607_05302.finalize_correct`: `(finalize hσ st).mem.A` holds `expected`
  contiguously (`List.ofFn (finalize hσ st).mem.A = expected`).
* `Papers.arxiv_2607_05302.finalize_blockCopies_le`: total block copies in `finalize` are at
  most `2 * ⌊n / b⌋ + (f - σ - ⌊n / b⌋) ≤ 2 * ⌊n / b⌋ + σ`.
* `Papers.arxiv_2607_05302.radSort_eq_lsdRadixSort`, `radSort_perm`, `radSort_sorted`,
  `radSort_stable`: end-to-end correctness and stability of Algorithm 2.
* `Papers.arxiv_2607_05302.radSort_nonvacuous_witness`: concrete intended-domain witness.
-/

public section

namespace Papers.arxiv_2607_05302

section PermSwapHelpers

/-- Compute the inverse permutation `π⁻¹` by scanning `0 .. m - 1` (Algorithm 7, `main.tex:595`). -/
def invertPerm {m : ℕ} (perm : Fin m → Fin m) : Fin m → Fin m :=
  (List.finRange m).foldl (fun inv i => Function.update inv (perm i) i) (fun j => j)

/-- Swap the values assigned to `i₁` and `i₂` in `perm` (Algorithm 7, `main.tex:587-591`):
maps `i₁ ↦ j₂` and `i₂ ↦ j₁`. -/
def swapPerm {m : ℕ} (perm : Fin m → Fin m) (i₁ j₁ i₂ j₂ : Fin m) : Fin m → Fin m :=
  Function.update (Function.update perm i₁ j₂) i₂ j₁

private theorem invertPerm_foldl_prefix {m : ℕ} (perm : Fin m → Fin m)
    (hinj : Function.Injective perm) (k : ℕ) (hk : k ≤ m) :
    ∀ (i : Fin m), i.val < k →
      ((List.finRange m).take k).foldl (fun inv t => Function.update inv (perm t) t) (fun j => j)
        (perm i) = i := by
  induction k with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk'])]
        simp
      intro i hi
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hik : i.val = k
      · have hfin : i = ⟨k, hk'⟩ := Fin.ext hik
        rw [hfin, Function.update_self]
      · have hne_i : i ≠ ⟨k, hk'⟩ := fun h => hik (congrArg Fin.val h)
        have hne_p : perm i ≠ perm ⟨k, hk'⟩ := fun h => hne_i (hinj h)
        rw [Function.update_of_ne hne_p]
        exact ih (Nat.le_of_lt hk') i (by omega)

/-- `invertPerm perm` is a left inverse of any bijective `perm` (`π⁻¹[π[i]] = i`). -/
theorem invertPerm_left_inv {m : ℕ} {perm : Fin m → Fin m} (hbij : Function.Bijective perm)
    (i : Fin m) : invertPerm perm (perm i) = i := by
  have h := invertPerm_foldl_prefix perm hbij.1 m (le_refl m) i i.isLt
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- `invertPerm perm` is a right inverse of any bijective `perm` (`π[π⁻¹[j]] = j`). -/
theorem invertPerm_right_inv {m : ℕ} {perm : Fin m → Fin m} (hbij : Function.Bijective perm)
    (j : Fin m) : perm (invertPerm perm j) = j := by
  obtain ⟨i, rfl⟩ := hbij.2 j
  rw [invertPerm_left_inv hbij i]

/-- Evaluating `swapPerm` at `i₁` gives `j₂` (assuming `perm i₁ = j₁`, `perm i₂ = j₂`). -/
theorem swapPerm_apply_left {m : ℕ} {perm : Fin m → Fin m} {i₁ j₁ i₂ j₂ : Fin m}
    (h1 : perm i₁ = j₁) (h2 : perm i₂ = j₂) :
    swapPerm perm i₁ j₁ i₂ j₂ i₁ = j₂ := by
  unfold swapPerm
  by_cases hEq : i₁ = i₂
  · subst hEq
    rw [Function.update_self, ← h1, h2]
  · rw [Function.update_of_ne hEq, Function.update_self]

/-- Evaluating `swapPerm` at `i₂` gives `j₁`. -/
theorem swapPerm_apply_right {m : ℕ} (perm : Fin m → Fin m) (i₁ j₁ i₂ j₂ : Fin m) :
    swapPerm perm i₁ j₁ i₂ j₂ i₂ = j₁ := by
  unfold swapPerm
  rw [Function.update_self]

/-- Evaluating `swapPerm` at any `i ∉ {i₁, i₂}` returns `perm i`. -/
theorem swapPerm_apply_other {m : ℕ} (perm : Fin m → Fin m) {i₁ j₁ i₂ j₂ i : Fin m}
    (hne1 : i ≠ i₁) (hne2 : i ≠ i₂) :
    swapPerm perm i₁ j₁ i₂ j₂ i = perm i := by
  unfold swapPerm
  rw [Function.update_of_ne hne2, Function.update_of_ne hne1]

/-- `swapPerm` preserves the mutual-inverse relation `(π, π⁻¹)`
(Equation (3), `main.tex:640-642`). -/
theorem swapPerm_inv_left {m : ℕ} {perm permInv : Fin m → Fin m}
    (hL : ∀ i, permInv (perm i) = i)
    {i₁ j₁ i₂ j₂ : Fin m} (h1 : perm i₁ = j₁) (h2 : perm i₂ = j₂) (i : Fin m) :
    swapPerm permInv j₁ i₁ j₂ i₂ (swapPerm perm i₁ j₁ i₂ j₂ i) = i := by
  have hi1 : permInv j₁ = i₁ := h1 ▸ hL i₁
  have hi2 : permInv j₂ = i₂ := h2 ▸ hL i₂
  by_cases hEq2 : i = i₂
  · subst hEq2
    rw [swapPerm_apply_right, swapPerm_apply_left hi1 hi2]
  · by_cases hEq1 : i = i₁
    · subst hEq1
      rw [swapPerm_apply_left h1 h2, swapPerm_apply_right]
    · rw [swapPerm_apply_other _ hEq1 hEq2]
      have hp1 : perm i ≠ j₁ := fun h => hEq1 (by rw [← hL i, h, hi1])
      have hp2 : perm i ≠ j₂ := fun h => hEq2 (by rw [← hL i, h, hi2])
      rw [swapPerm_apply_other _ hp1 hp2, hL i]

/-- Right-inverse companion to `swapPerm_inv_left`. -/
theorem swapPerm_inv_right {m : ℕ} {perm permInv : Fin m → Fin m}
    (hL : ∀ i, permInv (perm i) = i) (hR : ∀ j, perm (permInv j) = j)
    {i₁ j₁ i₂ j₂ : Fin m} (h1 : perm i₁ = j₁) (h2 : perm i₂ = j₂) (j : Fin m) :
    swapPerm perm i₁ j₁ i₂ j₂ (swapPerm permInv j₁ i₁ j₂ i₂ j) = j := by
  have hi1 : permInv j₁ = i₁ := h1 ▸ hL i₁
  have hi2 : permInv j₂ = i₂ := h2 ▸ hL i₂
  exact swapPerm_inv_left hR hi1 hi2 j

end PermSwapHelpers

section FinalizeDefs

variable {α : Type*} {n σ b : ℕ}

/-- Left-to-right element copy `A[k .. k + l - 1] ← blockat(jIn)[0 .. l - 1]` (Algorithm 7,
`main.tex:604,614`), reading live from the mutating memory `mem`. -/
def pullBlockToA (mem : Memory α n σ b) (jIn : Fin (numBlocks n σ b)) (k l : ℕ) :
    Memory α n σ b :=
  ((List.finRange b).take l).foldl
    (fun m idx =>
      let val := readBlockAt m jIn idx
      if h : k + idx.val < n then
        { m with A := Function.update m.A ⟨k + idx.val, h⟩ val }
      else
        m)
    mem

/-- Working state of Algorithm 7 (`finalize`, `main.tex:647-656`). -/
@[ext] structure FinalizeState (α : Type*) (n σ b : ℕ) where
  /-- Current physical memory `(A, T)`. -/
  mem : Memory α n σ b
  /-- Current block permutation `π`. -/
  perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)
  /-- Inverse permutation `π⁻¹`. -/
  permInv : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)
  /-- Logical index `i_free` of an unallocated block. -/
  iFree : Fin (numBlocks n σ b)
  /-- Physical index `j_free = π[i_free]`. -/
  jFree : Fin (numBlocks n σ b)
  /-- Cursor `i_P` into `P`. -/
  iP : ℕ
  /-- Number of elements `k` written into `A[0 .. k - 1]` so far. -/
  k : ℕ
  /-- Number of physical block copies performed so far (push + pull). -/
  blockCopies : ℕ

/-- Initial state of Algorithm 7 (`main.tex:593-595`). -/
def finalizeInit (hσ : 0 < σ) (inputSt : RadsortState α n σ b) : FinalizeState α n σ b :=
  let zeroIdx : Fin (numBlocks n σ b) :=
    ⟨0, by rw [numBlocks_eq_div_add]; have := Nat.zero_le (n / b); omega⟩
  { mem := inputSt.mem
    perm := inputSt.perm
    permInv := invertPerm inputSt.perm
    iFree := zeroIdx
    jFree := inputSt.perm zeroIdx
    iP := 0
    k := 0
    blockCopies := 0 }

/-- One iteration `m ∈ Fin ⌊n / b⌋` of Loop 1 of Algorithm 7 (`main.tex:596-610`), corresponding
to `i_in = σ + m` and target physical block `j_out = i_in + σ = 2σ + m` in `A` (repaired from
the sign typo `i_in - σ` on `main.tex:598`, matching Section 2.4, `main.tex:627,632,665`). -/
def finalizeLoop1Step (inputSt : RadsortState α n σ b) (fs : FinalizeState α n σ b)
    (m : Fin (n / b)) : FinalizeState α n σ b :=
  let iIn : Fin (numBlocks n σ b) := ⟨σ + m.val, by rw [numBlocks_eq_div_add]; omega⟩
  let jIn := fs.perm iIn
  let jOut : Fin (numBlocks n σ b) := ⟨2 * σ + m.val, by rw [numBlocks_eq_div_add]; omega⟩
  let iOut0 := fs.permInv jOut
  let needPush : Bool := decide (iIn.val < iOut0.val ∧ iOut0.val < inputSt.f)
  let mem1 := if needPush then copyBlock fs.mem jOut fs.jFree else fs.mem
  let perm1 := if needPush then swapPerm fs.perm iOut0 jOut fs.iFree fs.jFree else fs.perm
  let permInv1 := if needPush then swapPerm fs.permInv jOut iOut0 fs.jFree fs.iFree else fs.permInv
  let iOut := if needPush then fs.iFree else iOut0
  let res := sizeOfNextBlock inputSt iIn.val fs.iP
  let l := res.1
  let mem2 := pullBlockToA mem1 jIn fs.k l
  let perm2 := swapPerm perm1 iOut jOut iIn jIn
  let permInv2 := swapPerm permInv1 jOut iOut jIn iIn
  let iFree' := if iIn ≠ iOut then iOut else fs.iFree
  let jFree' := if iIn ≠ iOut then jIn else fs.jFree
  let copies' := fs.blockCopies + (if needPush then 2 else 1)
  { mem := mem2
    perm := perm2
    permInv := permInv2
    iFree := iFree'
    jFree := jFree'
    iP := res.2
    k := fs.k + l
    blockCopies := copies' }

/-- State right after Loop 1 of Algorithm 7 (`main.tex:596-610`), before Loop 2. -/
def finalizeAfterLoop1 (hσ : 0 < σ) (inputSt : RadsortState α n σ b) : FinalizeState α n σ b :=
  (List.finRange (n / b)).foldl (finalizeLoop1Step inputSt) (finalizeInit hσ inputSt)

/-- One iteration of Loop 2 of Algorithm 7 (`main.tex:611-616`) copying a remaining block in `T`
directly into `A[k .. k + l - 1]`. -/
def finalizeLoop2Step (inputSt : RadsortState α n σ b) (fs : FinalizeState α n σ b)
    (iIn : ℕ) : FinalizeState α n σ b :=
  let res := sizeOfNextBlock inputSt iIn fs.iP
  let l := res.1
  if h : iIn < numBlocks n σ b then
    let jIn := fs.perm ⟨iIn, h⟩
    { fs with
      mem := pullBlockToA fs.mem jIn fs.k l
      iP := res.2
      k := fs.k + l
      blockCopies := fs.blockCopies + 1 }
  else
    { fs with iP := res.2 }

/-- Full Algorithm 7 (`finalize`, `main.tex:584-619`). -/
def finalize (hσ : 0 < σ) (inputSt : RadsortState α n σ b) : FinalizeState α n σ b :=
  let fs1 := finalizeAfterLoop1 hσ inputSt
  let remCount := inputSt.f - (σ + n / b)
  ((List.range remCount).map (σ + n / b + ·)).foldl (finalizeLoop2Step inputSt) fs1

/-- Literal first step of Algorithm 7 using the source typo `j_out = i_in - σ` (`main.tex:598`)
at `i_in = σ`. See `finalizeLiteral_jOut_counterexample`. -/
def finalizeLiteralFirstStep (hσ : 0 < σ) (inputSt : RadsortState α n σ b) :
    FinalizeState α n σ b :=
  let fs := finalizeInit hσ inputSt
  let iIn : Fin (numBlocks n σ b) :=
    ⟨σ, by have := numBlocks_eq_div_add n σ b; have := Nat.zero_le (n / b); omega⟩
  let jIn := fs.perm iIn
  let jOut : Fin (numBlocks n σ b) :=
    ⟨iIn.val - σ, by have := numBlocks_eq_div_add n σ b; have := Nat.zero_le (n / b); omega⟩
  let iOut0 := fs.permInv jOut
  let needPush : Bool := decide (iIn.val < iOut0.val ∧ iOut0.val < inputSt.f)
  let mem1 := if needPush then copyBlock fs.mem jOut fs.jFree else fs.mem
  let perm1 := if needPush then swapPerm fs.perm iOut0 jOut fs.iFree fs.jFree else fs.perm
  let permInv1 := if needPush then swapPerm fs.permInv jOut iOut0 fs.jFree fs.iFree else fs.permInv
  let iOut := if needPush then fs.iFree else iOut0
  let res := sizeOfNextBlock inputSt iIn.val fs.iP
  let l := res.1
  let mem2 := pullBlockToA mem1 jIn fs.k l
  let perm2 := swapPerm perm1 iOut jOut iIn jIn
  let permInv2 := swapPerm permInv1 jOut iOut jIn iIn
  { mem := mem2
    perm := perm2
    permInv := permInv2
    iFree := if iIn ≠ iOut then iOut else fs.iFree
    jFree := if iIn ≠ iOut then jIn else fs.jFree
    iP := res.2
    k := fs.k + l
    blockCopies := fs.blockCopies + (if needPush then 2 else 1) }

end FinalizeDefs

section FinalizeProof

variable {α : Type*} {n σ b : ℕ}

/-- Key memory-safety specification of `pullBlockToA`: copying `l ≤ b` elements left-to-right
from physical block `jIn` into `A[k .. k + l - 1]` works even when `jIn` overlaps `A[k..]`
provided `jIn` is in `T` (`jIn < 2σ`) or starts at or after `k` (`k ≤ (jIn - 2σ) * b`). It
writes the exact elements of `readBlockPrefix mem jIn l` into `A[k .. k + l - 1]`, preserves
`A[0 .. k - 1]`, preserves all of `T`, and preserves every physical block `p` with `p < 2σ` or
`k + l ≤ (p - 2σ) * b`. -/
private theorem pullBlockToA_spec (mem : Memory α n σ b) (jIn : Fin (numBlocks n σ b))
    {k l : ℕ} (hl : l ≤ b) (hkn : k + l ≤ n)
    (hsafe : 2 * σ ≤ jIn.val → k ≤ (jIn.val - 2 * σ) * b) :
    let mem' := pullBlockToA mem jIn k l
    mem'.T = mem.T ∧
    (∀ (pos : Fin n), pos.val < k → mem'.A pos = mem.A pos) ∧
    (∀ (idx : Fin b) (hidx : idx.val < l),
      mem'.A ⟨k + idx.val, by omega⟩ = readBlockAt mem jIn idx) ∧
    (∀ (p : Fin (numBlocks n σ b)), (2 * σ ≤ p.val → k + l ≤ (p.val - 2 * σ) * b) →
      ∀ (idx : Fin b), readBlockAt mem' p idx = readBlockAt mem p idx) := by
  have hfold : ∀ (t : ℕ) (ht : t ≤ l),
      let m := ((List.finRange b).take t).foldl
        (fun m idx =>
          let val := readBlockAt m jIn idx
          if h : k + idx.val < n then
            { m with A := Function.update m.A ⟨k + idx.val, h⟩ val }
          else m) mem
      m.T = mem.T ∧
      (∀ (pos : Fin n), pos.val < k → m.A pos = mem.A pos) ∧
      (∀ (pos : Fin n), k + t ≤ pos.val → m.A pos = mem.A pos) ∧
      (∀ (idx : Fin b) (hidx : idx.val < t),
        m.A ⟨k + idx.val, by omega⟩ = readBlockAt mem jIn idx) := by
    intro t ht
    induction t with
    | zero =>
        refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
        have ht_lt : t < l := Nat.lt_of_succ_le ht
        have ht_b : t < b := Nat.lt_of_lt_of_le ht_lt hl
        obtain ⟨ihT, ihLo, ihHi, ihMid⟩ := ih (Nat.le_of_lt ht_lt)
        have htake : (List.finRange b).take (t + 1) = (List.finRange b).take t ++ [⟨t, ht_b⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [ht_b])]
          simp
        dsimp only
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set m₀ := ((List.finRange b).take t).foldl _ mem
        have hkt_n : k + t < n := by omega
        have hread_eq : readBlockAt m₀ jIn ⟨t, ht_b⟩ = readBlockAt mem jIn ⟨t, ht_b⟩ := by
          by_cases hjT : jIn.val < 2 * σ
          · rw [readBlockAt_in_T m₀ hjT, readBlockAt_in_T mem hjT, ihT]
          · have hjA : 2 * σ ≤ jIn.val := Nat.le_of_not_lt hjT
            rw [readBlockAt_in_A m₀ hjA, readBlockAt_in_A mem hjA]
            have hge : k + t ≤ (jIn.val - 2 * σ) * b + t := by
              have := hsafe hjA
              omega
            exact ihHi _ hge
        simp only [hkt_n, ↓reduceDIte, hread_eq]
        refine ⟨ihT, ?_, ?_, ?_⟩
        · intro pos hpos
          have hne : pos ≠ ⟨k + t, hkt_n⟩ := fun h => by
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [Function.update_of_ne hne]
          exact ihLo pos hpos
        · intro pos hpos
          have hne : pos ≠ ⟨k + t, hkt_n⟩ := fun h => by
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [Function.update_of_ne hne]
          exact ihHi pos (by omega)
        · intro idx hidx
          by_cases hEq : idx.val = t
          · have hfin_idx : idx = ⟨t, ht_b⟩ := Fin.ext hEq
            have hfin_pos : (⟨k + idx.val, by omega⟩ : Fin n) = ⟨k + t, hkt_n⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin_pos, Function.update_self, hfin_idx]
          · have hne : (⟨k + idx.val, by omega⟩ : Fin n) ≠ ⟨k + t, hkt_n⟩ := fun h => by
              have hv := congrArg Fin.val h
              dsimp only at hv
              omega
            rw [Function.update_of_ne hne]
            exact ihMid idx (by omega)
  obtain ⟨hT, hLo, hHi, hMid⟩ := hfold l (le_refl l)
  change (pullBlockToA mem jIn k l).T = mem.T at hT
  change ∀ (pos : Fin n), k + l ≤ pos.val → (pullBlockToA mem jIn k l).A pos = mem.A pos at hHi
  refine ⟨hT, hLo, hMid, ?_⟩
  intro p hp idx
  by_cases hpT : p.val < 2 * σ
  · rw [readBlockAt_in_T _ hpT, readBlockAt_in_T _ hpT, hT]
  · have hpA : 2 * σ ≤ p.val := Nat.le_of_not_lt hpT
    rw [readBlockAt_in_A _ hpA, readBlockAt_in_A _ hpA]
    have hge : k + l ≤ (p.val - 2 * σ) * b + idx.val := by
      have := hp hpA
      omega
    exact hHi _ hge

/-- Prefix `A[0 .. k - 1]` as a `List α`. -/
private def prefixOfA (A : Fin n → α) (k : ℕ) : List α :=
  (List.ofFn A).take k

private theorem prefixOfA_extend {mem : Memory α n σ b} {p : Fin (numBlocks n σ b)}
    {A₁ A₂ : Fin n → α} {k l : ℕ}
    (hkn : k + l ≤ n) (hl : l ≤ b)
    (hlo : ∀ (pos : Fin n), pos.val < k → A₂ pos = A₁ pos)
    (hmid : ∀ (idx : Fin b) (hidx : idx.val < l),
      A₂ ⟨k + idx.val, by omega⟩ = readBlockAt mem p idx) :
    prefixOfA A₂ (k + l) = prefixOfA A₁ k ++ readBlockPrefix mem p l := by
  unfold prefixOfA
  apply List.ext_getElem
  · simp [Nat.min_eq_left hkn, Nat.min_eq_left (by omega : k ≤ n), Nat.min_eq_left hl]
  · intro pos h1 h2
    have hpos_lt : pos < k + l := by
      simpa only [List.length_take, List.length_ofFn, Nat.min_eq_left hkn] using h1
    by_cases hlt : pos < k
    · rw [List.getElem_take, List.getElem_ofFn,
        List.getElem_append_left (by simp [Nat.min_eq_left (by omega : k ≤ n), hlt]),
        List.getElem_take, List.getElem_ofFn]
      exact hlo ⟨pos, by omega⟩ hlt
    · have hge : k ≤ pos := Nat.le_of_not_lt hlt
      have hlen1 : ((List.ofFn A₁).take k).length = k := by
        simp [Nat.min_eq_left (by omega : k ≤ n)]
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_append_right (by omega)]
      simp only [hlen1]
      rw [getElem_readBlockPrefix]
      have hfin : (⟨pos, by omega⟩ : Fin n) = ⟨k + (pos - k), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hmid ⟨pos - k, by omega⟩ (by dsimp only; omega)

/-- Logical slice of blocks `σ .. σ + m - 1` from `inputSt`. -/
private def logicalPrefix (inputSt : RadsortState α n σ b) (m : ℕ) : List α :=
  (List.range m).flatMap fun r =>
    if h : σ + r < numBlocks n σ b then
      readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + r, h⟩) (blockLenAt inputSt (σ + r))
    else []

private theorem length_logicalPrefix_le {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) {m : ℕ} (hm : m ≤ inputSt.f - σ) :
    (logicalPrefix inputSt m).length ≤ n := by
  obtain ⟨kAct, hp⟩ := hinv.exists_partial
  have hfull : logicalPrefix inputSt (inputSt.f - σ) = expected := by
    unfold logicalPrefix
    rw [← hp.logicalElements_eq_flatMap hinv.sigma_lt_f, hinv.logical_eq]
  have hsplit : List.range (inputSt.f - σ) =
      List.range m ++ (List.range (inputSt.f - σ)).drop m := by
    have htt : (List.range (inputSt.f - σ)).take m = List.range m := by
      rw [List.take_range, Nat.min_eq_left hm]
    conv_lhs => rw [← List.take_append_drop m (List.range (inputSt.f - σ)), htt]
  have hlen : (logicalPrefix inputSt (inputSt.f - σ)).length = n := by
    rw [hfull, hinv.expected_length]
  unfold logicalPrefix at hlen ⊢
  rw [hsplit, List.flatMap_append, List.length_append] at hlen
  omega

/-- Loop 1 invariant for Algorithm 7 after processing `m` iterations (`0 ≤ m ≤ ⌊n / b⌋`). -/
private structure Loop1Inv (inputSt : RadsortState α n σ b) (kAct : ℕ)
    (fs : FinalizeState α n σ b) (m : ℕ) : Prop where
  inv_left : ∀ i, fs.permInv (fs.perm i) = i
  inv_right : ∀ j, fs.perm (fs.permInv j) = j
  placed : ∀ r < m, ∀ (h1 : σ + r < numBlocks n σ b) (h2 : 2 * σ + r < numBlocks n σ b),
    fs.perm ⟨σ + r, h1⟩ = ⟨2 * σ + r, h2⟩
  free_unalloc : fs.iFree.val < σ ∨ inputSt.f ≤ fs.iFree.val
  free_eq : fs.perm fs.iFree = fs.jFree
  cursor_valid : PartialCursorValid inputSt kAct (σ + m) fs.iP
  k_le_mul : fs.k ≤ m * b
  k_eq_len : fs.k = (logicalPrefix inputSt m).length
  prefix_eq : prefixOfA fs.mem.A fs.k = logicalPrefix inputSt m
  unproc_intact : ∀ (i : Fin (numBlocks n σ b)), σ + m ≤ i.val → i.val < inputSt.f →
    ∀ j : Fin b, readBlockAt fs.mem (fs.perm i) j = readBlockAt inputSt.mem (inputSt.perm i) j
  copies_le : fs.blockCopies ≤ 2 * m

private theorem finalizeLoop1Step_inv (hb : 0 < b) {inputSt : RadsortState α n σ b}
    {expected : List α} (hinv : DataInvariant inputSt expected)
    {kAct : ℕ} (hp : PartialTableValidAt inputSt kAct)
    {fs : FinalizeState α n σ b} {m : Fin (n / b)}
    (h1 : Loop1Inv inputSt kAct fs m.val) :
    Loop1Inv inputSt kAct (finalizeLoop1Step inputSt fs m) (m.val + 1) := by
  have hf_min : σ + n / b + 1 ≤ inputSt.f := hinv.fill_ge_min hb
  have hm_lt_f : σ + m.val < inputSt.f := by omega
  have hiIn_nb : σ + m.val < numBlocks n σ b := by have := numBlocks_eq_div_add n σ b; omega
  have hjOut_nb : 2 * σ + m.val < numBlocks n σ b := by have := numBlocks_eq_div_add n σ b; omega
  set iIn : Fin (numBlocks n σ b) := ⟨σ + m.val, hiIn_nb⟩
  set jIn := fs.perm iIn
  set jOut : Fin (numBlocks n σ b) := ⟨2 * σ + m.val, hjOut_nb⟩
  set iOut0 := fs.permInv jOut
  have hjOut_perm : fs.perm iOut0 = jOut := h1.inv_right jOut
  -- `iOut0` cannot lie in `[σ, σ + m)` because `fs.perm` maps `[σ, σ + m)` onto `[2σ, 2σ + m)`
  have hiOut0_not_placed : ¬(σ ≤ iOut0.val ∧ iOut0.val < σ + m.val) := by
    rintro ⟨hge, hlt⟩
    have hnb := numBlocks_eq_div_add n σ b
    have hpl := h1.placed (iOut0.val - σ) (by omega) (by omega) (by omega)
    have hfin : (⟨σ + (iOut0.val - σ), by omega⟩ :
        Fin (numBlocks n σ b)) = iOut0 := Fin.ext (by dsimp only; omega)
    rw [hfin, hjOut_perm] at hpl
    have hv := congrArg Fin.val hpl
    dsimp only [jOut] at hv
    omega
  -- Similarly `jIn` cannot lie in `[2σ, 2σ + m)`
  have hjIn_not_prevA : 2 * σ ≤ jIn.val → 2 * σ + m.val ≤ jIn.val := by
    intro hjA
    by_contra hlt
    have hnb := numBlocks_eq_div_add n σ b
    have hr : jIn.val - 2 * σ < m.val := by omega
    have hpl := h1.placed (jIn.val - 2 * σ) hr (by omega) (by omega)
    have hfin : (⟨2 * σ + (jIn.val - 2 * σ), by omega⟩ :
        Fin (numBlocks n σ b)) = jIn := Fin.ext (by dsimp only; omega)
    rw [hfin] at hpl
    have hEq := congrArg fs.permInv hpl
    rw [h1.inv_left, h1.inv_left] at hEq
    have hv := congrArg Fin.val hEq
    dsimp only [iIn] at hv
    omega
  -- Similarly `fs.jFree` cannot lie in `[2σ, 2σ + m)`
  have hjFree_not_prevA : 2 * σ ≤ fs.jFree.val → 2 * σ + m.val ≤ fs.jFree.val := by
    intro hjA
    by_contra hlt
    have hnb := numBlocks_eq_div_add n σ b
    have hr : fs.jFree.val - 2 * σ < m.val := by omega
    have hpl := h1.placed (fs.jFree.val - 2 * σ) hr (by omega) (by omega)
    have hfin : (⟨2 * σ + (fs.jFree.val - 2 * σ), by omega⟩ :
        Fin (numBlocks n σ b)) = fs.jFree := Fin.ext (by dsimp only; omega)
    have hEq0 : fs.perm ⟨σ + (fs.jFree.val - 2 * σ), by omega⟩ =
        fs.perm fs.iFree := (hpl.trans hfin).trans h1.free_eq.symm
    have hEq := congrArg fs.permInv hEq0
    rw [h1.inv_left, h1.inv_left] at hEq
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    rcases h1.free_unalloc with hlt_σ | hge_f <;> omega
  -- Step 1: analyze the optional push (`mem1, perm1, permInv1, iOut`)
  set needPush : Bool := decide (iIn.val < iOut0.val ∧ iOut0.val < inputSt.f)
  set mem1 := if needPush then copyBlock fs.mem jOut fs.jFree else fs.mem
  set perm1 := if needPush then swapPerm fs.perm iOut0 jOut fs.iFree fs.jFree else fs.perm
  set permInv1 := if needPush then swapPerm fs.permInv jOut iOut0 fs.jFree fs.iFree else fs.permInv
  set iOut := if needPush then fs.iFree else iOut0
  have h1_invL : ∀ i, permInv1 (perm1 i) = i := by
    intro i
    by_cases hP : needPush = true
    · simp only [perm1, permInv1, hP, ↓reduceIte]
      exact swapPerm_inv_left h1.inv_left hjOut_perm h1.free_eq i
    · simp only [perm1, permInv1, hP, Bool.false_eq_true, ↓reduceIte]
      exact h1.inv_left i
  have h1_invR : ∀ j, perm1 (permInv1 j) = j := by
    intro j
    by_cases hP : needPush = true
    · simp only [perm1, permInv1, hP, ↓reduceIte]
      exact swapPerm_inv_right h1.inv_left h1.inv_right hjOut_perm h1.free_eq j
    · simp only [perm1, permInv1, hP, Bool.false_eq_true, ↓reduceIte]
      exact h1.inv_right j
  have h1_iOut_eq : perm1 iOut = jOut := by
    by_cases hP : needPush = true
    · simp only [perm1, iOut, hP, ↓reduceIte]
      exact swapPerm_apply_right fs.perm iOut0 jOut fs.iFree fs.jFree
    · simp only [perm1, iOut, hP, Bool.false_eq_true, ↓reduceIte]
      exact hjOut_perm
  have h1_iIn_eq : perm1 iIn = jIn := by
    by_cases hP : needPush = true
    · simp only [perm1, hP, ↓reduceIte]
      have hcond : iIn.val < iOut0.val ∧ iOut0.val < inputSt.f := by
        simpa [needPush, decide_eq_true_eq] using hP
      have hne1 : iIn ≠ iOut0 := fun h => by
        have hv := congrArg Fin.val h
        omega
      have hne2 : iIn ≠ fs.iFree := fun h => by
        have hv := congrArg Fin.val h
        rcases h1.free_unalloc with hlt_σ | hge_f <;> (dsimp only [iIn] at hv; omega)
      exact swapPerm_apply_other fs.perm hne1 hne2
    · simp only [perm1, hP, Bool.false_eq_true, ↓reduceIte]
      rfl
  have h1_iOut_free_or_self : iOut = iIn ∨ iOut.val < σ ∨ inputSt.f ≤ iOut.val := by
    by_cases hP : needPush = true
    · simp only [iOut, hP, ↓reduceIte]
      exact Or.inr h1.free_unalloc
    · simp only [iOut, hP, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬(iIn.val < iOut0.val ∧ iOut0.val < inputSt.f) := by
        intro hcond
        exact hP (by simp [needPush, hcond])
      by_cases hEq : iOut0 = iIn
      · exact Or.inl hEq
      · right
        have hne : iOut0.val ≠ σ + m.val := fun h => hEq (Fin.ext h)
        dsimp only [iIn] at hnot
        omega
  have h1_placed : ∀ (r : ℕ) (hr : r < m.val)
      (ha : σ + r < numBlocks n σ b) (hb' : 2 * σ + r < numBlocks n σ b),
      perm1 ⟨σ + r, ha⟩ = ⟨2 * σ + r, hb'⟩ := by
    intro r hr ha hb'
    by_cases hP : needPush = true
    · simp only [perm1, hP, ↓reduceIte]
      have hcond : iIn.val < iOut0.val ∧ iOut0.val < inputSt.f := by
        simpa [needPush, decide_eq_true_eq] using hP
      have hne1 : (⟨σ + r, ha⟩ : Fin (numBlocks n σ b)) ≠ iOut0 := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [iIn] at hcond
        dsimp only at hv
        omega
      have hne2 : (⟨σ + r, ha⟩ : Fin (numBlocks n σ b)) ≠ fs.iFree := fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        rcases h1.free_unalloc with hlt_σ | hge_f <;> omega
      rw [swapPerm_apply_other fs.perm hne1 hne2]
      exact h1.placed r hr ha hb'
    · simp only [perm1, hP, Bool.false_eq_true, ↓reduceIte]
      exact h1.placed r hr ha hb'
  have h1_prefixA : ∀ (pos : Fin n), pos.val < fs.k → mem1.A pos = fs.mem.A pos := by
    intro pos hpos
    by_cases hP : needPush = true
    · simp only [mem1, hP, ↓reduceIte]
      apply copyBlock_A_of_lt_block
      intro hjA
      have hge := hjFree_not_prevA hjA
      have hmul : m.val * b ≤ (fs.jFree.val - 2 * σ) * b :=
        Nat.mul_le_mul_right b (by omega)
      have := h1.k_le_mul
      omega
    · simp only [mem1, hP, Bool.false_eq_true, ↓reduceIte]
  have h1_unproc : ∀ (i : Fin (numBlocks n σ b)), σ + m.val ≤ i.val → i.val < inputSt.f →
      ∀ j : Fin b, readBlockAt mem1 (perm1 i) j = readBlockAt inputSt.mem (inputSt.perm i) j := by
    intro i hi hif j
    by_cases hP : needPush = true
    · simp only [mem1, perm1, hP, ↓reduceIte]
      have hcond : iIn.val < iOut0.val ∧ iOut0.val < inputSt.f := by
        simpa [needPush, decide_eq_true_eq] using hP
      by_cases hiEq : i = iOut0
      · subst hiEq
        rw [swapPerm_apply_left hjOut_perm h1.free_eq, readBlockAt_copyBlock_self, ← hjOut_perm]
        exact h1.unproc_intact iOut0 hi hif j
      · have hne_free : i ≠ fs.iFree := fun h => by
          have hv := congrArg Fin.val h
          rcases h1.free_unalloc with hlt_σ | hge_f <;> omega
        rw [swapPerm_apply_other fs.perm hiEq hne_free]
        have hne_jFree : fs.perm i ≠ fs.jFree := fun h => by
          have hEq := congrArg fs.permInv (h.trans h1.free_eq.symm)
          rw [h1.inv_left, h1.inv_left] at hEq
          exact hne_free hEq
        rw [readBlockAt_copyBlock_of_ne _ _ _ _ hne_jFree]
        exact h1.unproc_intact i hi hif j
    · simp only [mem1, perm1, hP, Bool.false_eq_true, ↓reduceIte]
      exact h1.unproc_intact i hi hif j
  -- Step 2: analyze `sizeOfNextBlock` and `pullBlockToA`
  obtain ⟨hres_len, hres_cur⟩ := hp.sizeOfNextBlock_step hinv.sigma_lt_f hm_lt_f h1.cursor_valid
  set l := (sizeOfNextBlock inputSt iIn.val fs.iP).1
  have hl_eq : l = blockLenAt inputSt (σ + m.val) := hres_len
  have hl_le : l ≤ b := hl_eq ▸ hp.blockLenAt_le (σ + m.val) hm_lt_f
  have hlog_succ :
      logicalPrefix inputSt (m.val + 1) =
        logicalPrefix inputSt m.val ++
          readBlockPrefix inputSt.mem (inputSt.perm iIn) (blockLenAt inputSt (σ + m.val)) := by
    unfold logicalPrefix
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [hiIn_nb, ↓reduceDIte]
    rfl
  have hkn : fs.k + l ≤ n := by
    have hlen_next : (logicalPrefix inputSt (m.val + 1)).length ≤ n :=
      length_logicalPrefix_le hinv (by omega)
    rw [hlog_succ, List.length_append, length_readBlockPrefix,
      Nat.min_eq_left (hp.blockLenAt_le (σ + m.val) hm_lt_f), ← h1.k_eq_len, ← hl_eq] at hlen_next
    exact hlen_next
  have hjIn_safe : 2 * σ ≤ jIn.val → fs.k ≤ (jIn.val - 2 * σ) * b := by
    intro hjA
    have hge := hjIn_not_prevA hjA
    have hmul : m.val * b ≤ (jIn.val - 2 * σ) * b := Nat.mul_le_mul_right b (by omega)
    have := h1.k_le_mul
    omega
  obtain ⟨_, h2_loA, h2_midA, h2_blocks⟩ := pullBlockToA_spec mem1 jIn hl_le hkn hjIn_safe
  set mem2 := pullBlockToA mem1 jIn fs.k l
  set perm2 := swapPerm perm1 iOut jOut iIn jIn
  set permInv2 := swapPerm permInv1 jOut iOut jIn iIn
  -- Verify every remaining block `i ∈ [σ + m + 1, f)` sits at `perm2 i = perm1 i` which is
  -- NOT in `[2σ, 2σ + m]` (hence untouched by `pullBlockToA`!)
  have h2_unproc : ∀ (i : Fin (numBlocks n σ b)), σ + (m.val + 1) ≤ i.val → i.val < inputSt.f →
      ∀ j : Fin b, readBlockAt mem2 (perm2 i) j = readBlockAt inputSt.mem (inputSt.perm i) j := by
    intro i hi hif j
    have hne_iIn : i ≠ iIn := fun h => by
      have hv := congrArg Fin.val h
      dsimp only [iIn] at hv
      omega
    have hne_iOut : i ≠ iOut := by
      intro hEq
      subst hEq
      rcases h1_iOut_free_or_self with hself | hlt_σ | hge_f
      · exact hne_iIn hself
      · omega
      · omega
    have hperm2_i : perm2 i = perm1 i := swapPerm_apply_other perm1 hne_iOut hne_iIn
    rw [hperm2_i]
    have hblock_safe : 2 * σ ≤ (perm1 i).val → fs.k + l ≤ ((perm1 i).val - 2 * σ) * b := by
      intro hpA
      have hne_jOut : perm1 i ≠ jOut := fun h => by
        have hEq := congrArg permInv1 (h.trans h1_iOut_eq.symm)
        rw [h1_invL, h1_invL] at hEq
        exact hne_iOut hEq
      have hge_m1 : 2 * σ + (m.val + 1) ≤ (perm1 i).val := by
        by_contra hlt
        by_cases hEq_m : (perm1 i).val = 2 * σ + m.val
        · exact hne_jOut (Fin.ext hEq_m)
        · have hr : (perm1 i).val - 2 * σ < m.val := by omega
          have hnb := numBlocks_eq_div_add n σ b
          have hpl := h1_placed ((perm1 i).val - 2 * σ) hr (by omega) (by omega)
          have hfin : (⟨2 * σ + ((perm1 i).val - 2 * σ), by omega⟩ :
              Fin (numBlocks n σ b)) = perm1 i := Fin.ext (by dsimp only; omega)
          rw [hfin] at hpl
          have hEq := congrArg permInv1 hpl
          rw [h1_invL, h1_invL] at hEq
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          omega
      have hmul : (m.val + 1) * b ≤ ((perm1 i).val - 2 * σ) * b :=
        Nat.mul_le_mul_right b (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have := h1.k_le_mul
      omega
    rw [h2_blocks (perm1 i) hblock_safe j]
    exact h1_unproc i (by omega) hif j
  -- Verify `prefixOfA mem2.A (fs.k + l) = logicalPrefix inputSt (m.val + 1)`
  have hprefix_next : prefixOfA mem2.A (fs.k + l) = logicalPrefix inputSt (m.val + 1) := by
    rw [hlog_succ, ← h1.prefix_eq]
    have hread_iIn : readBlockPrefix mem1 jIn l =
        readBlockPrefix inputSt.mem (inputSt.perm iIn) (blockLenAt inputSt (σ + m.val)) := by
      rw [hl_eq]
      apply readBlockPrefix_congr
      intro idx
      rw [← h1_iIn_eq]
      exact h1_unproc iIn (by dsimp only [iIn]; exact le_refl _) hm_lt_f idx
    rw [← hread_iIn]
    exact prefixOfA_extend hkn hl_le
      (fun pos hpos => (h2_loA pos hpos).trans (h1_prefixA pos hpos))
      h2_midA
  -- Assemble all `Loop1Inv` fields for `m + 1`
  have hstep_eq : finalizeLoop1Step inputSt fs m =
      { mem := mem2
        perm := perm2
        permInv := permInv2
        iFree := if iIn ≠ iOut then iOut else fs.iFree
        jFree := if iIn ≠ iOut then jIn else fs.jFree
        iP := (sizeOfNextBlock inputSt iIn.val fs.iP).2
        k := fs.k + l
        blockCopies := fs.blockCopies + (if needPush then 2 else 1) } := rfl
  rw [hstep_eq]
  refine
    { inv_left := fun i =>
        swapPerm_inv_left h1_invL h1_iOut_eq h1_iIn_eq i
      inv_right := fun j =>
        swapPerm_inv_right h1_invL h1_invR h1_iOut_eq h1_iIn_eq j
      placed := fun r hr ha hb' => ?_
      free_unalloc := ?_
      free_eq := ?_
      cursor_valid := by
        have hadd : σ + (m.val + 1) = σ + m.val + 1 := by omega
        rw [hadd]
        exact hres_cur
      k_le_mul := by
        dsimp only
        rw [Nat.add_mul, Nat.one_mul]
        have := h1.k_le_mul
        omega
      k_eq_len := by
        dsimp only
        rw [hlog_succ, List.length_append, length_readBlockPrefix,
          Nat.min_eq_left (hp.blockLenAt_le (σ + m.val) hm_lt_f), ← h1.k_eq_len, ← hl_eq]
      prefix_eq := hprefix_next
      unproc_intact := h2_unproc
      copies_le := by
        dsimp only
        have := h1.copies_le
        split_ifs <;> omega }
  · dsimp only [perm2]
    by_cases hrm : r = m.val
    · have hfin1 : (⟨σ + r, ha⟩ : Fin (numBlocks n σ b)) = iIn :=
        Fin.ext (by dsimp only [iIn]; omega)
      have hfin2 : (⟨2 * σ + r, hb'⟩ : Fin (numBlocks n σ b)) = jOut :=
        Fin.ext (by dsimp only [jOut]; omega)
      rw [hfin1, hfin2]
      exact swapPerm_apply_right perm1 iOut jOut iIn jIn
    · have hr_lt : r < m.val := by omega
      have hne_iIn : (⟨σ + r, ha⟩ : Fin (numBlocks n σ b)) ≠ iIn := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [iIn] at hv
        omega
      have hne_iOut : (⟨σ + r, ha⟩ : Fin (numBlocks n σ b)) ≠ iOut := by
        intro hEq
        rcases h1_iOut_free_or_self with hself | hlt_σ | hge_f
        · exact hne_iIn (hEq.trans hself)
        · have hv := congrArg Fin.val hEq
          dsimp only at hv
          omega
        · have hv := congrArg Fin.val hEq
          dsimp only at hv
          omega
      rw [swapPerm_apply_other perm1 hne_iOut hne_iIn]
      exact h1_placed r hr_lt ha hb'
  · dsimp only
    split_ifs with hne
    · rcases h1_iOut_free_or_self with hself | hlt_σ | hge_f
      · exact absurd hself.symm hne
      · exact Or.inl hlt_σ
      · exact Or.inr hge_f
    · exact h1.free_unalloc
  · dsimp only [perm2]
    split_ifs with hne
    · exact swapPerm_apply_left h1_iOut_eq h1_iIn_eq
    · have hEq : iIn = iOut := not_not.mp hne
      have hP_false : needPush = false := by
        by_contra hP_true
        have hP' : needPush = true := Bool.eq_true_of_not_eq_false hP_true
        have hiOut_eq : iOut = fs.iFree := by simp [iOut, hP']
        rw [hiOut_eq] at hEq
        have hv := congrArg Fin.val hEq
        dsimp only [iIn] at hv
        rcases h1.free_unalloc with hlt_σ | hge_f <;> omega
      have hperm1_free : perm1 fs.iFree = fs.jFree := by
        simp [perm1, hP_false, h1.free_eq]
      have hfree_ne_iIn : fs.iFree ≠ iIn := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [iIn] at hv
        rcases h1.free_unalloc with hlt_σ | hge_f <;> omega
      have hfree_ne_iOut : fs.iFree ≠ iOut := by
        rw [← hEq]
        exact hfree_ne_iIn
      rw [swapPerm_apply_other perm1 hfree_ne_iOut hfree_ne_iIn, hperm1_free]

/-- Loop 1 establishes `Loop1Inv` at `m = ⌊n / b⌋`. -/
private theorem finalizeAfterLoop1_inv (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected)
    {kAct : ℕ} (hp : PartialTableValidAt inputSt kAct) :
    Loop1Inv inputSt kAct (finalizeAfterLoop1 hσ inputSt) (n / b) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n / b),
      Loop1Inv inputSt kAct
        (((List.finRange (n / b)).take m).foldl (finalizeLoop1Step inputSt)
          (finalizeInit hσ inputSt)) m := by
    intro m hm
    induction m with
    | zero =>
        simp only [List.take_zero, List.foldl_nil]
        exact
          { inv_left := invertPerm_left_inv hinv.perm_bijective
            inv_right := invertPerm_right_inv hinv.perm_bijective
            placed := fun _ hr => absurd hr (Nat.not_lt_zero _)
            free_unalloc := Or.inl hσ
            free_eq := rfl
            cursor_valid := by
              change PartialCursorValid inputSt kAct (σ + 0) 0
              rw [Nat.add_zero]
              exact hp.cursor_init
            k_le_mul := by simp [finalizeInit]
            k_eq_len := by simp [finalizeInit, logicalPrefix]
            prefix_eq := by simp [finalizeInit, prefixOfA, logicalPrefix]
            unproc_intact := fun _ _ _ _ => rfl
            copies_le := by simp [finalizeInit] }
    | succ m ih =>
        have hm' : m < n / b := Nat.lt_of_succ_le hm
        have htake : (List.finRange (n / b)).take (m + 1) =
            (List.finRange (n / b)).take m ++ [⟨m, hm'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hm'])]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact finalizeLoop1Step_inv hb hinv hp (ih (Nat.le_of_lt hm'))
  have hall := hprefix (n / b) (le_refl _)
  rw [List.take_of_length_le (by simp)] at hall
  exact hall

/-- After Loop 1 of `finalize` (`main.tex:632-635`), every remaining allocated logical block
`i ∈ [σ + ⌊n / b⌋, f)` resides in the scratch buffer `T` (`π[i] < 2σ`), and there are at most
`σ` remaining blocks. -/
theorem finalize_remaining_in_T (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) :
    inputSt.f - (σ + n / b) ≤ σ ∧
      ∀ (i : Fin (numBlocks n σ b)), σ + n / b ≤ i.val → i.val < inputSt.f →
        ((finalizeAfterLoop1 hσ inputSt).perm i).val < 2 * σ := by
  obtain ⟨kAct, hp⟩ := hinv.exists_partial
  have hl1 := finalizeAfterLoop1_inv hσ hb hinv hp
  refine ⟨?_, ?_⟩
  · have := hinv.f_le_numBlocks
    have := numBlocks_eq_div_add n σ b
    omega
  · intro i hi hif
    by_contra hge
    have hnb := numBlocks_eq_div_add n σ b
    have hpA : 2 * σ ≤ ((finalizeAfterLoop1 hσ inputSt).perm i).val := Nat.le_of_not_lt hge
    have hr : ((finalizeAfterLoop1 hσ inputSt).perm i).val - 2 * σ < n / b := by
      have hlt := ((finalizeAfterLoop1 hσ inputSt).perm i).isLt
      omega
    have hpl := hl1.placed (((finalizeAfterLoop1 hσ inputSt).perm i).val - 2 * σ) hr
      (by omega) (by omega)
    have hfin : (⟨2 * σ + (((finalizeAfterLoop1 hσ inputSt).perm i).val - 2 * σ),
        by omega⟩ : Fin (numBlocks n σ b)) =
        (finalizeAfterLoop1 hσ inputSt).perm i := Fin.ext (by dsimp only; omega)
    rw [hfin] at hpl
    have hEq := congrArg (finalizeAfterLoop1 hσ inputSt).permInv hpl
    rw [hl1.inv_left, hl1.inv_left] at hEq
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    omega

/-- Loop 2 invariant for Algorithm 7 after processing `t` remaining blocks
(`0 ≤ t ≤ f - σ - ⌊n / b⌋`). -/
private structure Loop2Inv (inputSt : RadsortState α n σ b) (kAct : ℕ)
    (perm1 : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (fs : FinalizeState α n σ b) (t : ℕ) : Prop where
  perm_eq : fs.perm = perm1
  cursor_valid : PartialCursorValid inputSt kAct (σ + n / b + t) fs.iP
  k_eq_len : fs.k = (logicalPrefix inputSt (n / b + t)).length
  prefix_eq : prefixOfA fs.mem.A fs.k = logicalPrefix inputSt (n / b + t)
  rem_intact : ∀ (i : Fin (numBlocks n σ b)), σ + n / b + t ≤ i.val → i.val < inputSt.f →
    (perm1 i).val < 2 * σ ∧
      ∀ j : Fin b, readBlockAt fs.mem (perm1 i) j = readBlockAt inputSt.mem (inputSt.perm i) j
  copies_le : fs.blockCopies ≤ 2 * (n / b) + t

/-- Correctness and block-copy bound of Algorithm 7 (`finalize`, `main.tex:584-619`): for any
state satisfying `DataInvariant inputSt expected`, `finalize` writes `expected` contiguously into
`A[0 .. n - 1]` using at most `2 * ⌊n / b⌋ + (f - σ - ⌊n / b⌋) ≤ 2 * ⌊n / b⌋ + σ` block copies. -/
theorem finalize_spec (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) :
    List.ofFn (finalize hσ inputSt).mem.A = expected ∧
      (finalize hσ inputSt).k = n ∧
      (finalize hσ inputSt).blockCopies ≤ 2 * (n / b) + (inputSt.f - (σ + n / b)) ∧
      (finalize hσ inputSt).blockCopies ≤ 2 * (n / b) + σ := by
  obtain ⟨kAct, hp⟩ := hinv.exists_partial
  have hf_min : σ + n / b + 1 ≤ inputSt.f := hinv.fill_ge_min hb
  have hl1 := finalizeAfterLoop1_inv hσ hb hinv hp
  obtain ⟨hrem_le_σ, hrem_in_T⟩ := finalize_remaining_in_T hσ hb hinv
  set fs1 := finalizeAfterLoop1 hσ inputSt
  set remCount := inputSt.f - (σ + n / b)
  have hloop2 : ∀ (t : ℕ) (ht : t ≤ remCount),
      Loop2Inv inputSt kAct fs1.perm
        ((((List.range remCount).map (σ + n / b + ·)).take t).foldl
          (finalizeLoop2Step inputSt) fs1) t := by
    intro t ht
    induction t with
    | zero =>
        simp only [List.take_zero, List.foldl_nil]
        exact
          { perm_eq := rfl
            cursor_valid := hl1.cursor_valid
            k_eq_len := hl1.k_eq_len
            prefix_eq := hl1.prefix_eq
            rem_intact := fun i hi hif =>
              ⟨hrem_in_T i hi hif, hl1.unproc_intact i hi hif⟩
            copies_le := hl1.copies_le }
    | succ t ih =>
        have ht_lt : t < remCount := Nat.lt_of_succ_le ht
        have hih := ih (Nat.le_of_lt ht_lt)
        have htake : ((List.range remCount).map (σ + n / b + ·)).take (t + 1) =
            ((List.range remCount).map (σ + n / b + ·)).take t ++ [σ + n / b + t] := by
          rw [List.take_succ_eq_append_getElem (by simp [ht_lt])]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (((List.range remCount).map (σ + n / b + ·)).take t).foldl
          (finalizeLoop2Step inputSt) fs1
        have hiIn_lt_f : σ + n / b + t < inputSt.f := by omega
        have hiIn_nb : σ + n / b + t < numBlocks n σ b :=
          Nat.lt_of_lt_of_le hiIn_lt_f hinv.f_le_numBlocks
        obtain ⟨hres_len, hres_cur⟩ :=
          hp.sizeOfNextBlock_step hinv.sigma_lt_f hiIn_lt_f hih.cursor_valid
        set l := (sizeOfNextBlock inputSt (σ + n / b + t) cur.iP).1
        have hl_le : l ≤ b := hres_len ▸ hp.blockLenAt_le (σ + n / b + t) hiIn_lt_f
        have hlog_succ :
            logicalPrefix inputSt (n / b + (t + 1)) =
              logicalPrefix inputSt (n / b + t) ++
                readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + n / b + t, hiIn_nb⟩)
                  (blockLenAt inputSt (σ + n / b + t)) := by
          unfold logicalPrefix
          have hadd : n / b + (t + 1) = (n / b + t) + 1 := by omega
          rw [hadd, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          have hadd2 : σ + (n / b + t) = σ + n / b + t := by omega
          simp only [hadd2, hiIn_nb, ↓reduceDIte]
        have hkn : cur.k + l ≤ n := by
          have hlen_next : (logicalPrefix inputSt (n / b + (t + 1))).length ≤ n :=
            length_logicalPrefix_le hinv (by omega)
          rw [hlog_succ, List.length_append, length_readBlockPrefix,
            Nat.min_eq_left (hp.blockLenAt_le (σ + n / b + t) hiIn_lt_f),
            ← hih.k_eq_len, ← hres_len] at hlen_next
          exact hlen_next
        obtain ⟨hjIn_T, hjIn_intact⟩ := hih.rem_intact ⟨σ + n / b + t, hiIn_nb⟩
          (by dsimp only; exact le_refl _) hiIn_lt_f
        have hjIn_safe : 2 * σ ≤ (cur.perm ⟨σ + n / b + t, hiIn_nb⟩).val →
            cur.k ≤ ((cur.perm ⟨σ + n / b + t, hiIn_nb⟩).val - 2 * σ) * b := by
          rw [hih.perm_eq]
          omega
        obtain ⟨h2T, h2Lo, h2Mid, _⟩ :=
          pullBlockToA_spec cur.mem (cur.perm ⟨σ + n / b + t, hiIn_nb⟩) hl_le hkn hjIn_safe
        unfold finalizeLoop2Step
        dsimp only
        simp only [hiIn_nb, ↓reduceDIte]
        refine
          { perm_eq := hih.perm_eq
            cursor_valid := by
              have hadd : σ + n / b + (t + 1) = σ + n / b + t + 1 := by omega
              rw [hadd]
              exact hres_cur
            k_eq_len := by
              rw [hlog_succ, List.length_append, length_readBlockPrefix,
                Nat.min_eq_left (hp.blockLenAt_le (σ + n / b + t) hiIn_lt_f),
                ← hih.k_eq_len, ← hres_len]
            prefix_eq := ?_
            rem_intact := fun i hi hif => ?_
            copies_le := by dsimp only; have := hih.copies_le; omega }
        · rw [hlog_succ, ← hih.prefix_eq]
          have hread : readBlockPrefix cur.mem (cur.perm ⟨σ + n / b + t, hiIn_nb⟩) l =
              readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + n / b + t, hiIn_nb⟩)
                (blockLenAt inputSt (σ + n / b + t)) := by
            rw [hres_len, hih.perm_eq]
            exact readBlockPrefix_congr hjIn_intact _
          rw [← hread]
          exact prefixOfA_extend hkn hl_le h2Lo h2Mid
        · obtain ⟨hT_i, hInt_i⟩ := hih.rem_intact i (by omega) hif
          refine ⟨hT_i, fun j => ?_⟩
          rw [readBlockAt_in_T _ hT_i, h2T, ← readBlockAt_in_T _ hT_i]
          exact hInt_i j
  have hfinal := hloop2 remCount (le_refl remCount)
  rw [List.take_of_length_le (by simp)] at hfinal
  change Loop2Inv inputSt kAct fs1.perm (finalize hσ inputSt) remCount at hfinal
  have hq0 : 0 ≤ n / b := Nat.zero_le _
  have hfull_idx : n / b + remCount = inputSt.f - σ := by omega
  have hfull_log : logicalPrefix inputSt (n / b + remCount) = expected := by
    rw [hfull_idx]
    unfold logicalPrefix
    rw [← hp.logicalElements_eq_flatMap hinv.sigma_lt_f, hinv.logical_eq]
  have hk_n : (finalize hσ inputSt).k = n := by
    rw [hfinal.k_eq_len, hfull_log, hinv.expected_length]
  have hA_eq : List.ofFn (finalize hσ inputSt).mem.A = expected := by
    have hpref := hfinal.prefix_eq
    rw [hk_n, hfull_log] at hpref
    unfold prefixOfA at hpref
    rw [List.take_of_length_le (by simp)] at hpref
    exact hpref
  have hcop1 := hfinal.copies_le
  exact ⟨hA_eq, hk_n, hcop1, by omega⟩

/-- Correctness of Algorithm 7 (`finalize`, `main.tex:584-619`): `List.ofFn (finalize hσ st).mem.A`
equals the exact logical element sequence `expected`. -/
theorem finalize_correct (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) :
    List.ofFn (finalize hσ inputSt).mem.A = expected :=
  (finalize_spec hσ hb hinv).1

/-- Block-copy bound of Algorithm 7 (`main.tex:692-695`): `finalize` performs at most
`2 * ⌊n / b⌋ + (f - σ - ⌊n / b⌋) ≤ 2 * ⌊n / b⌋ + σ` block copies. -/
theorem finalize_blockCopies_le (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) :
    (finalize hσ inputSt).blockCopies ≤ 2 * (n / b) + (inputSt.f - (σ + n / b)) ∧
      (finalize hσ inputSt).blockCopies ≤ 2 * (n / b) + σ :=
  ⟨(finalize_spec hσ hb hinv).2.2.1, (finalize_spec hσ hb hinv).2.2.2⟩

end FinalizeProof

section FullRadSort

variable {α : Type*} {n nt σ b : ℕ}

/-- Apply `d` Radsort rounds processing key positions `nt - 1` down to `nt - d`. -/
def radsortRoundsFrom (hσ : 0 < σ) (key : α → Fin nt → Fin σ) :
    ℕ → RadsortState α n σ b → RadsortState α n σ b
  | 0, st => st
  | d + 1, st =>
      if h : nt - (d + 1) < nt then
        radsortRound hσ (radsortRoundsFrom hσ key d st) (fun x => key x ⟨nt - (d + 1), h⟩)
      else
        radsortRoundsFrom hσ key d st

/-- **Algorithm 2 (`radSort`, `main.tex:124-136`)**: full Radsort algorithm executing `setup`,
`n_t` rounds of `(sortPhase; fixupPhase)` for `t = n_t - 1, ..., 0`, and `finalize`. -/
def radSort (hσ : 0 < σ) (A : Fin n → α) (initT : Fin (2 * σ * b) → α)
    (key : α → Fin nt → Fin σ) : Fin n → α :=
  let st0 := setup A initT
  let stSorted := radsortRoundsFrom hσ key nt st0
  (finalize hσ stSorted).mem.A

/-- After `d` rounds of Radsort, all five Data Invariants hold with logical sequence equal to
`lsdRadixSortFrom key d (List.ofFn A)`. -/
theorem radsortRoundsFrom_dataInvariant (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) (key : α → Fin nt → Fin σ) (d : ℕ) :
    DataInvariant (radsortRoundsFrom hσ key d (setup A initT))
      (lsdRadixSortFrom key d (List.ofFn A)) := by
  induction d with
  | zero =>
      rw [lsdRadixSortFrom_zero]
      exact setup_dataInvariant hσ hb A initT
  | succ d ih =>
      rw [radsortRoundsFrom, lsdRadixSortFrom_succ]
      split_ifs with hlt
      · exact radsortRound_dataInvariant hσ hb ih (fun x => key x ⟨nt - (d + 1), hlt⟩)
      · exact ih

/-- **Main Theorem (Exact Equivalence with LSD Radix Sort, Algorithms 1 & 2)**:
`radSort` produces the exact same output array as `n_t` rounds of conventional out-of-place LSD
radix sort (`lsdRadixSort`). -/
theorem radSort_eq_lsdRadixSort (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) (key : α → Fin nt → Fin σ) :
    List.ofFn (radSort hσ A initT key) = lsdRadixSort key (List.ofFn A) := by
  rw [lsdRadixSort_eq_from]
  exact finalize_correct hσ hb (radsortRoundsFrom_dataInvariant hσ hb A initT key nt)

/-- **Main Theorem (Permutation)**: `radSort` outputs a permutation of the input array `A`. -/
theorem radSort_perm (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) (key : α → Fin nt → Fin σ) :
    (List.ofFn (radSort hσ A initT key)).Perm (List.ofFn A) := by
  rw [radSort_eq_lsdRadixSort hσ hb]
  exact lsdRadixSort_perm key (List.ofFn A)

/-- **Main Theorem (Lexicographic Sortedness)**: `radSort` sorts `A` into ascending lexicographic
order on the `n_t`-tuples of keys `(key(A[i], 0), ..., key(A[i], n_t - 1))`. -/
theorem radSort_sorted (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) (key : α → Fin nt → Fin σ) :
    (List.ofFn (radSort hσ A initT key)).Pairwise (fun x y => toLex (key x) ≤ toLex (key y)) := by
  rw [radSort_eq_lsdRadixSort hσ hb]
  exact lsdRadixSort_sorted key (List.ofFn A)

/-- **Main Theorem (Stability)**: `radSort` is stable — elements sharing any full key tuple `c`
retain their exact relative order from the input array `A`. -/
theorem radSort_stable (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) (key : α → Fin nt → Fin σ) (c : Fin nt → Fin σ) :
    (List.ofFn (radSort hσ A initT key)).filter (fun x => decide (key x = c)) =
      (List.ofFn A).filter (fun x => decide (key x = c)) := by
  rw [radSort_eq_lsdRadixSort hσ hb]
  exact lsdRadixSort_stable key (List.ofFn A) c

end FullRadSort

section CounterexampleAndWitness

/-- Public counterexample refuting the literal sign typo `j_out = i_in - σ` in Algorithm 7
(`main.tex:598`): for `n = 4`, `σ = 2`, `b = 2` (`n_π = 6`, `f = 5`), consider a valid
`DataInvariant` state representing `[10, 11, 20, 21]` in which:
- logical block `2 = σ` (elements `[10, 11]`) sits in `T` at physical block `1`;
- logical block `3 = σ + 1` (elements `[20, 21]`) sits in `A[0..1]` at physical block `4 = 2σ`;
- logical block `4 = f - 1` is the empty partial block `(4, 0)` at physical block `2`;
- logical block `0` (unallocated) sits at physical block `0`.
In `finalizeLiteralFirstStep` (`j_out = i_in - σ = 0`), `i_out = π⁻¹[0] = 0` is unallocated,
so `A[0..1]` (physical block `4`) is NOT pushed away before `A[0..1] ← [10, 11]` overwrites it,
destroying logical block `3`'s data `[20, 21]` (`readBlockAt mem (π 3) 0` becomes `10 ≠ 20`).
In contrast, repaired `finalize` (`j_out = i_in + σ = 4`) restores `[10, 11, 20, 21]` intact. -/
theorem finalizeLiteral_jOut_counterexample :
    ∃ (st : RadsortState ℕ 4 2 2),
      DataInvariant st [10, 11, 20, 21] ∧
      let fsLit := finalizeLiteralFirstStep (by decide : 0 < 2) st
      readBlockAt fsLit.mem (fsLit.perm ⟨3, by decide⟩) ⟨0, by decide⟩ = 10 ∧
      readBlockAt st.mem (st.perm ⟨3, by decide⟩) ⟨0, by decide⟩ = 20 ∧
      List.ofFn (finalize (by decide : 0 < 2) st).mem.A = [10, 11, 20, 21] := by
  let perm : Fin (numBlocks 4 2 2) → Fin (numBlocks 4 2 2)
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => ⟨2, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  let A : Fin 4 → ℕ
    | ⟨0, _⟩ => 20
    | ⟨1, _⟩ => 21
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
  let T : Fin (2 * 2 * 2) → ℕ
    | ⟨2, _⟩ => 10
    | ⟨3, _⟩ => 11
    | _ => 0
  let st : RadsortState ℕ 4 2 2 :=
    { mem := { A := A, T := T }
      f := 5
      perm := perm
      partialBlocks := fun r => if r.val = 0 then (4, 0) else (6, 0) }
  have hp : PartialTableValidAt st 1 :=
    { active_pos := by decide
      active_le := by decide
      strictMono := by decide
      active_ge := by decide
      active_len_lt := by decide
      last_eq := by decide
      inactive_ge := by decide }
  have hlog : logicalElements st = [10, 11, 20, 21] := by
    rw [hp.logicalElements_eq_flatMap (by decide)]
    have hlen2 : blockLenAt st 2 = 2 :=
      hp.blockLenAt_of_not_active (by decide) (fun r hr => by
        have hr0 : r.val = 0 := by omega
        simp [st, hr0])
    have hlen3 : blockLenAt st 3 = 2 :=
      hp.blockLenAt_of_not_active (by decide) (fun r hr => by
        have hr0 : r.val = 0 := by omega
        simp [st, hr0])
    have hlen4 : blockLenAt st 4 = 0 := by
      have h0 := hp.blockLenAt_of_active (by decide) ⟨0, by decide⟩ (by decide)
      simpa [st] using h0
    have hblk2 : readBlockPrefix st.mem (st.perm ⟨2, by decide⟩) 2 = [10, 11] := by
      have hs2 := readBlockPrefix_succ st.mem (st.perm ⟨2, by decide⟩) ⟨1, by decide⟩
      have hs1 := readBlockPrefix_succ st.mem (st.perm ⟨2, by decide⟩) ⟨0, by decide⟩
      rw [hs2, hs1, readBlockPrefix_zero, List.nil_append,
        readBlockAt_in_T _ (by decide), readBlockAt_in_T _ (by decide)]
      rfl
    have hblk3 : readBlockPrefix st.mem (st.perm ⟨3, by decide⟩) 2 = [20, 21] := by
      have hs2 := readBlockPrefix_succ st.mem (st.perm ⟨3, by decide⟩) ⟨1, by decide⟩
      have hs1 := readBlockPrefix_succ st.mem (st.perm ⟨3, by decide⟩) ⟨0, by decide⟩
      rw [hs2, hs1, readBlockPrefix_zero, List.nil_append,
        readBlockAt_in_A _ (by decide), readBlockAt_in_A _ (by decide)]
      rfl
    have hrange3 : List.range (st.f - 2) = [0, 1, 2] := rfl
    rw [hrange3, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simp only [Nat.add_zero, show (2 + 1 : ℕ) = 3 from rfl, show (2 + 2 : ℕ) = 4 from rfl,
      show 2 < numBlocks 4 2 2 from by decide, show 3 < numBlocks 4 2 2 from by decide,
      show 4 < numBlocks 4 2 2 from by decide, ↓reduceDIte, hlen2, hlen3, hlen4, hblk2, hblk3,
      readBlockPrefix_zero, List.append_nil]
    rfl
  have hinv : DataInvariant st [10, 11, 20, 21] := by
    refine
      { perm_bijective := ?_
        sigma_lt_f := by decide
        f_le_numBlocks := by decide
        exists_partial := ⟨1, hp⟩
        logical_eq := hlog
        expected_length := by decide }
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun j =>
        match j with
        | ⟨0, _⟩ => ⟨0, by decide⟩
        | ⟨1, _⟩ => ⟨2, by decide⟩
        | ⟨2, _⟩ => ⟨4, by decide⟩
        | ⟨3, _⟩ => ⟨1, by decide⟩
        | ⟨4, _⟩ => ⟨3, by decide⟩
        | ⟨5, _⟩ => ⟨5, by decide⟩,
      by decide, by decide⟩
  have horig : readBlockAt st.mem (st.perm ⟨3, by decide⟩) ⟨0, by decide⟩ = 20 := by
    rw [readBlockAt_in_A _ (by decide)]
    rfl
  have hcorrupt :
      readBlockAt (finalizeLiteralFirstStep (by decide : 0 < 2) st).mem
        ((finalizeLiteralFirstStep (by decide : 0 < 2) st).perm ⟨3, by decide⟩)
        ⟨0, by decide⟩ = 10 := by
    have hinv0 : invertPerm st.perm ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hsz : (sizeOfNextBlock st 2 0).1 = 2 := by
      have hstep := hp.sizeOfNextBlock_step (by decide) (by decide : 2 < st.f) hp.cursor_init
      have hlen2 : blockLenAt st 2 = 2 :=
        hp.blockLenAt_of_not_active (by decide) (fun r hr => by
          have hr0 : r.val = 0 := by omega
          simp [st, hr0])
      rw [hstep.1, hlen2]
    have hperm_lit :
        (finalizeLiteralFirstStep (by decide : 0 < 2) st).perm ⟨3, by decide⟩ =
          ⟨4, by decide⟩ := by
      unfold finalizeLiteralFirstStep finalizeInit
      dsimp only
      have hj0 : ∀ h, (⟨2 - 2, h⟩ : Fin (numBlocks 4 2 2)) = ⟨0, by decide⟩ :=
        fun _ => rfl
      simp only [hj0, hinv0]
      simp [st, perm, swapPerm]
    have hmem_lit :
        (finalizeLiteralFirstStep (by decide : 0 < 2) st).mem =
          pullBlockToA st.mem ⟨1, by decide⟩ 0 2 := by
      unfold finalizeLiteralFirstStep finalizeInit
      dsimp only
      have hj0 : ∀ h, (⟨2 - 2, h⟩ : Fin (numBlocks 4 2 2)) = ⟨0, by decide⟩ :=
        fun _ => rfl
      simp only [hj0, hinv0, hsz]
      rfl
    rw [hperm_lit, hmem_lit, readBlockAt_in_A _ (by decide)]
    have hspec := pullBlockToA_spec st.mem ⟨1, by decide⟩ (k := 0) (l := 2) (by decide)
      (by decide) (by intro h; simp at h)
    have h0 := hspec.2.2.1 ⟨0, by decide⟩ (by decide)
    rw [readBlockAt_in_T _ (by decide)] at h0
    exact h0
  refine ⟨st, hinv, hcorrupt, horig, ?_⟩
  exact finalize_correct (by decide) (by decide) hinv

/-- Concrete non-degenerate intended-domain witness for Algorithm 2 (`radSort`): sorts `n = 10`
key-payload records with `nt = 3` key digits over alphabet `σ = 3` using block size `b = 3`
(with multiple partial blocks, block-boundary spills, and duplicate keys with distinct payloads),
confirming that the output is a stable, lexicographically sorted permutation of the input. -/
theorem radSort_nonvacuous_witness :
    ∃ (A : Fin 10 → (Fin 3 × Fin 3 × Fin 3) × ℕ)
      (initT : Fin (2 * 3 * 3) → (Fin 3 × Fin 3 × Fin 3) × ℕ),
      let key : (Fin 3 × Fin 3 × Fin 3) × ℕ → Fin 3 → Fin 3 := fun x t =>
        match t with
        | ⟨0, _⟩ => x.1.1
        | ⟨1, _⟩ => x.1.2.1
        | ⟨2, _⟩ => x.1.2.2
      let out := radSort (b := 3) (by decide : 0 < 3) A initT key
      (List.ofFn out).Perm (List.ofFn A) ∧
      (List.ofFn out).Pairwise (fun x y => toLex (key x) ≤ toLex (key y)) ∧
      ((List.ofFn out).filter fun x => decide (key x = fun _ => (1 : Fin 3))) =
        [((1, 1, 1), 101), ((1, 1, 1), 102)] := by
  let A : Fin 10 → (Fin 3 × Fin 3 × Fin 3) × ℕ
    | ⟨0, _⟩ => ((2, 0, 1), 1)
    | ⟨1, _⟩ => ((1, 1, 1), 101)
    | ⟨2, _⟩ => ((0, 2, 2), 2)
    | ⟨3, _⟩ => ((1, 0, 2), 3)
    | ⟨4, _⟩ => ((2, 0, 0), 4)
    | ⟨5, _⟩ => ((1, 1, 1), 102)
    | ⟨6, _⟩ => ((0, 0, 1), 5)
    | ⟨7, _⟩ => ((2, 2, 1), 6)
    | ⟨8, _⟩ => ((0, 2, 0), 7)
    | ⟨9, _⟩ => ((1, 2, 0), 8)
  let initT : Fin (2 * 3 * 3) → (Fin 3 × Fin 3 × Fin 3) × ℕ := fun _ => ((0, 0, 0), 0)
  let key : (Fin 3 × Fin 3 × Fin 3) × ℕ → Fin 3 → Fin 3 := fun x t =>
    match t with
    | ⟨0, _⟩ => x.1.1
    | ⟨1, _⟩ => x.1.2.1
    | ⟨2, _⟩ => x.1.2.2
  refine ⟨A, initT, radSort_perm (b := 3) (by decide) (by decide) A initT key,
    radSort_sorted (b := 3) (by decide) (by decide) A initT key, ?_⟩
  rw [radSort_stable (b := 3) (by decide) (by decide) A initT key (fun _ => (1 : Fin 3))]
  decide

end CounterexampleAndWitness

end Papers.arxiv_2607_05302
